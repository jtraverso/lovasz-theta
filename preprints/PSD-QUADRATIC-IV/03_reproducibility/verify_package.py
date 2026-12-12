#!/usr/bin/env python3
"""Verify frozen release bytes, coverage, public interfaces, and document parity.

This verifier validates the delivered evidence without a Lean runtime. Use
rebuild_formal.py to repeat the source compilation and public-import clients.
"""
from __future__ import annotations
import collections
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / '05_formalization/source'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()


def data(path):
    return json.loads(path.read_text())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def math_nodes(path):
    result = subprocess.run(['pandoc', '--from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart', '--to=json'],
                            input=path.read_text(), text=True, capture_output=True, check=True)
    values = []
    def walk(node):
        if isinstance(node, dict):
            if node.get('t') == 'Math':
                values.append(node['c'][1])
            for v in node.values():
                walk(v)
        elif isinstance(node, list):
            for v in node:
                walk(v)
    walk(json.loads(result.stdout))
    return values


def verify_hash_list(root, manifest):
    for entry in manifest:
        path = root / entry['path']
        require(path.is_file(), 'Missing file: ' + str(path))
        require(path.stat().st_size == entry['bytes'] and sha(path) == entry['sha256'],
                'Changed frozen file: ' + str(path))


def main():
    checks = {}
    version = data(ROOT / 'VERSION.json')
    require(version['version'] == '1.0.1', 'Wrong release edition')
    require(version['tag'] == 'paper-iv-v1.0.1', 'Wrong release tag')
    source_manifest = data(SOURCE / 'SOURCE-MANIFEST.json')
    verify_hash_list(SOURCE, source_manifest['files'])
    stored = {row['path'] for row in source_manifest['files']}
    actual = {p.relative_to(SOURCE).as_posix() for p in SOURCE.rglob('*')
              if p.is_file() and '__pycache__' not in p.parts}
    materialized = set(source_manifest.get('materialized_files', {}))
    for rel, entry in source_manifest.get('materialized_files', {}).items():
        path = SOURCE / rel
        if path.exists():
            require(path.is_file() and path.stat().st_size == entry['bytes'] and sha(path) == entry['sha256'],
                    'Materialized catalog differs: ' + rel)
    require(actual - materialized == stored | {'SOURCE-MANIFEST.json'}, 'Source manifest membership differs')
    checks['frozen_source_files'] = len(stored)

    selected = data(SOURCE / 'audit/FINAL-FREEZE-RECEIPT.json')
    export = data(SOURCE / 'audit/EXPORT-CLOSURE-RECEIPT.json')
    all_sources = data(SOURCE / 'audit/ALL-SOURCE-COMPILE-RECEIPT.json')
    manuscript = data(SOURCE / 'audit/MANUSCRIPT-EXPORT-RECEIPT.json')
    compatibility = data(SOURCE / 'audit/OPTIMIZATION-COMPATIBILITY.json')
    for label, receipt in [('selected', selected), ('export', export), ('all sources', all_sources),
                           ('manuscript', manuscript), ('compatibility', compatibility)]:
        require(receipt['status'] == 'PASS', label + ' gate did not pass')
    require(selected['unique_endpoints'] == manuscript['public_endpoints'] == 625,
            'Selected and public manuscript interface counts differ')
    endpoints = data(SOURCE / 'audit/FINAL-ENDPOINTS.json')
    api = data(SOURCE / 'audit/export/MANUSCRIPT-EXPORTED-API.json')
    require(len(endpoints) == len(api) == 625, 'Endpoint inventory length mismatch')
    require([r['name'] for r in endpoints] == [r['name'] for r in api], 'Endpoint order differs')
    require(len({r['name'] for r in endpoints}) == len(endpoints), 'Duplicate endpoint')
    for row, exposed in zip(endpoints, api):
        require(exposed['public'] and exposed['complete_kernel_type'], 'Endpoint is not public: ' + row['name'])
        for key, value in row.items():
            require(exposed[key] == value, 'Endpoint declaration changed: ' + row['name'])
        require(set(row['axioms']) <= ALLOWED, 'Unexpected endpoint axiom: ' + row['name'])
    require(not manuscript['missing_or_private_endpoints'], 'A manuscript endpoint is not exposed')
    for receipt in [manuscript, export]:
        for rel, expected in receipt['anchors'].items():
            if rel != 'audit/export/kernel-declarations.jsonl.gz':
                require(sha(SOURCE / rel) == expected, 'Formal evidence changed: ' + rel)
    require(sha(SOURCE / 'audit/FINAL-ENDPOINTS.json') == selected['endpoints_sha256'] ==
            compatibility['current_endpoints_sha256'], 'Selected endpoint anchors differ')
    require(compatibility['preserved_endpoints'] == 606 and compatibility['differences'] == [],
            'Baseline interfaces were not preserved')
    for receipt in [selected, export]:
        for rel, expected in receipt['configuration'].items():
            require(sha(SOURCE / rel) == expected, 'Pinned configuration differs: ' + rel)

    provenance_file = SOURCE / 'audit/ALL-SOURCE-PROVENANCE.json'
    require(sha(provenance_file) == all_sources['provenance_sha256'], 'All-source provenance changed')
    provenance = data(provenance_file)
    require(len(provenance) == all_sources['local_source_modules'] == all_sources['strict_passes'],
            'Incomplete all-source build')
    by_module = {row['module']: row for row in provenance}
    require(len(by_module) == len(provenance), 'Duplicate source-module receipt')
    for row in provenance:
        for path_key, hash_key in [('source', 'source_sha256'), ('receipt', 'receipt_sha256'),
                                   ('compiler_log', 'compiler_log_sha256')]:
            require(sha(SOURCE / row[path_key]) == row[hash_key], 'Compile evidence changed: ' + row[path_key])
        receipt = data(SOURCE / row['receipt'])
        require(receipt['status'] == 'PASS' and receipt['exit_code'] == 0,
                'Failed compile receipt: ' + row['module'])
        for dep, expected in row['dependencies'].items():
            require(by_module[dep]['olean_sha256'] == expected,
                    'Recorded compiled dependency differs: ' + dep)

    scope = data(SOURCE / 'audit/export/module-scope.json')
    classified = set(scope['modules']) | {r['module'] for r in scope['excluded']}
    local = {p.relative_to(SOURCE / 'lean').as_posix()[:-5].replace('/', '.')
             for p in (SOURCE / 'lean').rglob('*.lean') if '.lake' not in p.parts}
    require(local == classified, 'Some local Lean files are unclassified')
    require(local == set(by_module), 'All-source receipts do not cover exactly the delivered Lean sources')
    for module, expected in scope['sources'].items():
        require(sha(SOURCE / 'lean' / (module.replace('.', '/') + '.lean')) == expected,
                'Census source changed: ' + module)
    for row in scope['excluded']:
        require(sha(SOURCE / 'lean' / (row['module'].replace('.', '/') + '.lean')) == row['source_sha256'],
                'Excluded source changed: ' + row['module'])

    sys.path.insert(0, str(SOURCE / 'audit'))
    from assemble_export_catalog import validate_parts
    parts = validate_parts(SOURCE)
    kernel = data(SOURCE / 'audit/export/kernel-export-receipt.json')
    verification = data(SOURCE / 'audit/export/EXPORT-VERIFICATION.json')
    require(parts['catalog']['sha256'] == kernel['catalog_sha256'] == verification['catalog_sha256'],
            'Kernel catalog anchors differ')
    require(parts['catalog']['sha256'] == manuscript['anchors']['audit/export/kernel-declarations.jsonl.gz'],
            'Manuscript client used a different catalog')
    compressed = b''.join((SOURCE / part['path']).read_bytes() for part in parts['parts'])
    counts = collections.Counter(); names = set(); selected_by_name = {r['name']: r for r in api}
    found = set(); trailer = None
    with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
        for line in stream:
            row = json.loads(line)
            if row.get('record') == 'trailer':
                trailer = row
            if row.get('record') != 'declaration':
                continue
            require(row['name'] not in names, 'Duplicate kernel declaration')
            names.add(row['name']); counts['declarations'] += 1
            require(set(row['axioms']) <= ALLOWED, 'Unexpected kernel axiom: ' + row['name'])
            require(row['type'] and '⋯' not in row['type'] and '…' not in row['type'], 'Truncated kernel type')
            counts['theorems'] += row['kind'] == 'theorem'
            counts['proofs'] += bool(row['is_prop'])
            counts['public_proofs'] += bool(row['is_prop']) and row['visibility'] == 'public'
            if row['name'] in selected_by_name:
                expected = selected_by_name[row['name']]
                require(row['type'] == expected['complete_kernel_type'] and row['visibility'] == 'public',
                        'Public endpoint type differs from kernel catalog')
                found.add(row['name'])
    require(found == set(selected_by_name), 'Selected endpoint missing from census')
    require(trailer and trailer['status'] == 'PASS', 'Incomplete kernel census')
    for key, value in counts.items():
        require(trailer[key] == value == verification[key] == export[key], 'Kernel count mismatch: ' + key)
    checks.update(local_lean_files=len(local), selected_endpoints=len(api),
                  selected_kinds=dict(collections.Counter(r['kind'] for r in endpoints)),
                  **counts)

    coverage = data(ROOT / '02_validation/MANUSCRIPT-COVERAGE.json')
    require(coverage['status'] == 'PASS', 'Manuscript semantic coverage gate is incomplete')
    require(coverage['proved_entries'] == 38 and coverage['open_entries'] == 1, 'Statement inventory changed')
    require(coverage['baseline_statement_bodies_preserved'], 'Historical semantic correspondence changed')
    for rel, expected in coverage['inputs'].items():
        require(sha(ROOT / rel) == expected, 'Semantic-review input changed: ' + rel)
    for entry in coverage['statements']:
        if not entry['open']:
            require(entry['coverage_reference'], 'A proved statement has no semantic correspondence')
    checks['proved_statement_entries'] = coverage['proved_entries']
    checks['open_statement_entries'] = coverage['open_entries']

    en = ROOT / '01_manuscript/paper-iv-preprint-1.0.1-en.md'
    es = ROOT / '01_manuscript/paper-iv-preprint-1.0.1-es.md'
    men, mes = math_nodes(en), math_nodes(es)
    require(men == mes, 'Bilingual manuscript mathematics differs')
    tags = re.findall(r'\\tag\{([^}]+)\}', en.read_text())
    require(tags == re.findall(r'\\tag\{([^}]+)\}', es.read_text()) and len(tags) == len(set(tags)) == 84,
            'Equation tags differ or are duplicated')
    for p in [en, es]:
        text = p.read_text()
        require('Private author review' not in text and 'Revisión privada del autor' not in text,
                'Private review header remains')
        companion_links = re.findall(r'\]\(([^)]+companion-(?:en|es)\.md)\)', text)
        require(companion_links and all(re.fullmatch(
            r'https://github\.com/jtraverso/lovasz-theta/blob/[0-9a-f]{40}/preprints/PSD-QUADRATIC-IV/05_formalization/companion-(?:en|es)\.md', link)
            for link in companion_links), 'Companion link is not pinned and public')
        for target in re.findall(r'\]\(([^)]+)\)', text):
            if not re.match(r'https?:|mailto:|#', target):
                require((p.parent / target.split('#')[0]).is_file(), 'Broken local manuscript link: ' + target)
    checks['bilingual_math_expressions'] = len(men); checks['equation_tags'] = len(tags)

    exact = data(ROOT / '02_validation/EXACT-REPLAY-20261212.json')
    require(exact['status'] == 'PASS' and len(exact['checks']) == 3, 'Exact replay is incomplete')
    for row in exact['checks']:
        require(row['exit_code'] == 0 and sha(ROOT / row['log']) == row['log_sha256'] and
                sha(ROOT / '03_reproducibility' / row['program']) == row['program_sha256'],
                'Exact replay evidence changed: ' + row['program'])
    certo = data(ROOT / '02_validation/CERTO-REPLAY-20261212.json')
    require(certo['status'] == 'PASS' and len(certo['certificates']) == 9 and
            all(row['status'] == 'PASS' for row in certo['certificates']), 'Certo replay is incomplete')
    require(sha(ROOT / '02_validation/CERTO-REPLAY-20261212.log') == certo['log_sha256'],
            'Certo replay log differs')
    comparison = data(ROOT / '02_validation/CERTO-LEAN-SOURCE-COMPARISON.json')
    require(comparison['status'] == 'PASS' and len(comparison['files']) == 3, 'Certo source comparison is incomplete')
    for row in comparison['files']:
        require(row['identical'] and sha(SOURCE / 'lean' / row['file']) == row['sha256'],
                'Certo Lean identity changed: ' + row['file'])
    checks['exact_replays'] = 3; checks['certo_certificates'] = 9

    gates = data(ROOT / '02_validation/RELEASE-GATES.json')
    require(gates['status'] == 'PASS', 'Release gate is incomplete')
    for rel, expected in gates['evidence_sha256'].items():
        require(sha(ROOT / rel) == expected, 'Release evidence changed: ' + rel)
    for rel, expected in gates['document_sha256'].items():
        require(sha(ROOT / rel) == expected, 'Final document changed: ' + rel)
    checks['recorded_compilation'] = 'PASS'
    checks['recorded_public_import_clients'] = 'PASS'
    checks['recorded_semantic_review'] = 'PASS'
    checks['lean_recompiled_by_this_verifier'] = False
    checksum_path = ROOT / '04_integrity/SHA256SUMS.txt'
    expected_files = set()
    for line in checksum_path.read_text().splitlines():
        expected, rel = line.split('  ', 1)
        require(sha(ROOT / rel) == expected, 'Package checksum differs: ' + rel)
        require(rel not in expected_files, 'Duplicate package checksum entry')
        expected_files.add(rel)
    actual_files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
                    if p.is_file() and '__pycache__' not in p.parts}
    allowed_materialized = {'05_formalization/source/' + rel for rel in materialized} - expected_files
    require(actual_files - allowed_materialized == expected_files | {'04_integrity/SHA256SUMS.txt'},
            'Package file inventory differs')
    checks['checksummed_files'] = len(expected_files)
    print(json.dumps({'status': 'PASS', 'version': version['version'], 'checks': checks}, indent=2))


if __name__ == '__main__':
    main()
