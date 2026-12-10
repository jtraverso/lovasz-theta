#!/usr/bin/env python3
"""Check unchanged Lean build evidence and replay Certo in an isolated copy.

This does not invoke Lean. A recorded successful build is checked against its
exact source hashes, log hashes and declaration manifest; Certo is run anew.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, required=True)
    parser.add_argument('--baseline', type=Path, required=True)
    parser.add_argument('--certo', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    root = args.package.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    baseline = json.loads(args.baseline.read_text())
    checks = []
    for entry in baseline['files']:
        data = (root / entry['path']).read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert len(data) == entry['bytes'] and blob == entry['git_blob_sha1'], entry['path']
        checks.append({**entry, 'sha256': digest(data), 'status': 'PASS'})
    assert len(checks) == 101
    for prefix in ('05_formalization/source/', '03_reproducibility/certo/'):
        actual = {str(p.relative_to(root)) for p in (root / prefix).rglob('*') if p.is_file()}
        expected = {e['path'] for e in checks if e['path'].startswith(prefix)}
        assert actual == expected, (prefix, sorted(actual ^ expected))
    source = root / '05_formalization/source'
    manifest = json.loads((source / 'SOURCE-MANIFEST.json').read_text())
    for entry in manifest['files']:
        data = (source / entry['path']).read_bytes()
        assert len(data) == entry['bytes'] and digest(data) == entry['sha256']
    for entry in manifest['inherited_mathematical_sources']:
        data = (source / entry['source']).read_bytes()
        assert len(data) == entry['bytes'] and digest(data) == entry['sha256']
    build = json.loads((source / 'build-receipt.json').read_text())
    assert build['status'] == 'PASS'
    assert build['project_artifact_cache_present_before_rebuild'] is False
    assert build['all_project_modules_compiled_from_source'] is True
    assert build['warning_as_error'] is True
    for name, entry in build['artifact_hashes'].items():
        data = (source / name).read_bytes()
        assert len(data) == entry['bytes'] and digest(data) == entry['sha256'], name
    assert digest((source / 'SOURCE-MANIFEST.json').read_bytes()) == build['source_manifest_sha256']
    assert all(s['exit_code'] == 0 for s in build['stages'])
    log = (source / 'logs/build.log').read_text()
    assert 'Build completed successfully' in log
    modules = ['.'.join(p.relative_to(source / 'lean').with_suffix('').parts)
               for p in (source / 'lean').rglob('*.lean')]
    assert len(modules) == 20
    for module in modules:
        assert re.search(r'Built ' + re.escape(module) + r'(?:\s|\(|$)', log), module
    audit_text = (source / 'logs/axiom-audit.log').read_text()
    actual_axioms = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_text, re.S):
        actual_axioms[name] = sorted(x.strip() for x in body.split(',') if x.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", audit_text):
        actual_axioms[name] = []
    declaration = json.loads((source / 'declaration-manifest.json').read_text())
    expected_axioms = {d['name']: d['axioms'] for d in declaration['declarations']}
    assert actual_axioms == expected_axioms
    assert actual_axioms == json.loads((source / 'logs/axioms-by-declaration.json').read_text())
    counts = dict(Counter(d['kind'] for d in declaration['declarations']))
    assert len(actual_axioms) == 259 and counts['theorem'] == 195
    union = sorted(set().union(*(set(v) for v in actual_axioms.values())))
    assert union == ['Classical.choice', 'Quot.sound', 'propext']
    lock = json.loads((source / 'lean/lake-manifest.json').read_text())
    assert {p['name']: p['rev'] for p in lock['packages'] if p['type'] == 'git'} == {
        p['name']: p['revision'] for p in build['dependency_pins']}
    archive = root / '05_formalization/psd-iv-formal-preprint-1.0.zip'
    assert digest(archive.read_bytes()) == 'ff3b9acf03822c4f304e95cb9bf736cd6e79de5aeee31d6ef851ae8036cf157d'
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == 37
        for name in z.namelist():
            assert z.read(name) == (source / Path(name).relative_to('psd-iv-formal-preprint-1.0')).read_bytes()
    for entry in build['certo_lean_exports']:
        data = (source / entry['source']).read_bytes()
        assert digest(data) == entry['source_sha256']
        assert data == (root / '03_reproducibility/certo/lean-export' / (entry['module'] + '.lean')).read_bytes()
    version = subprocess.run([args.certo, '--version'], text=True, capture_output=True, check=True)
    (out / 'certo-version.log').write_text(version.stdout + version.stderr)
    with tempfile.TemporaryDirectory(prefix='paper-iv-final-certificates-') as temporary:
        work = Path(temporary)
        shutil.copytree(root / '03_reproducibility/certo', work / 'certo')
        shutil.copy2(root / '03_reproducibility/verify_certo.py', work / 'verify_certo.py')
        replay = subprocess.run([sys.executable, str(work / 'verify_certo.py'), '--certo', args.certo],
                                text=True, capture_output=True, check=True, timeout=600)
        (out / 'certo-replay.stdout.log').write_text(replay.stdout)
        (out / 'certo-replay.stderr.log').write_text(replay.stderr)
        replay_json = json.loads(replay.stdout)
        assert replay_json['status'] == 'PASS' and len(replay_json['certificates']) == 9
    for entry in checks:
        assert digest((root / entry['path']).read_bytes()) == entry['sha256']
    save(out / 'FORMAL-FINAL-INTEGRITY.json', {
        'status': 'PASS', 'baseline_commit': baseline['baseline_commit'],
        'baseline_project_tree': baseline['baseline_project_tree'],
        'files_verified': len(checks), 'source_files': 37, 'certo_files': 62,
        'source_manifest_files': len(manifest['files']), 'files': checks})
    save(out / 'FORMAL-FINAL-CERTO.json', {
        **replay_json, 'execution': 'new final verification on an isolated copy',
        'tool_version': version.stdout.strip(), 'sources_unchanged_after_execution': True})
    receipt = {
        'status': 'PASS', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'baseline_commit': baseline['baseline_commit'],
        'unchanged_source_and_certificates': 'PASS', 'baseline_files_verified': 101,
        'lean_build_evidence': 'RECORDED_PASS',
        'lean_evidence_source': '05_formalization/source/build-receipt.json and source/logs/',
        'lean_build_executed_by_this_check': False,
        'lean_build_log_hashes_rechecked': True,
        'all_project_modules_recorded_built': sorted(modules),
        'declaration_manifest_and_logged_axioms_agree': True,
        'lean_declarations': 259, 'lean_theorems': 195, 'kind_counts': counts,
        'axiom_union': union, 'source_manifest_files_verified': len(manifest['files']),
        'inherited_mathematical_files_unchanged': len(manifest['inherited_mathematical_sources']),
        'formal_archive_entries': 37, 'formal_archive_sha256': digest(archive.read_bytes()),
        'certo_replay': 'PASS', 'certo_certificates_reverified': 9,
        'certo_lean_exports_byte_identical_to_compiled_sources': 3,
        'new_native_or_external_kernel_replay': False,
        'global_graph_locality_formalized': False,
        'note': 'A successful clean Lean build and portable audit are preserved byte-for-byte from f0902fa. This final check verifies their source binding and transcripts; it does not claim a new local Lean build. GitHub CI is the separate fresh-build gate before tagging.'}
    save(out / 'FORMAL-FINAL-RECEIPT.json', receipt)
    print(json.dumps({k: receipt[k] for k in ('status', 'baseline_files_verified', 'lean_build_evidence',
                    'lean_declarations', 'lean_theorems', 'certo_replay', 'certo_certificates_reverified')}, indent=2))


if __name__ == '__main__':
    main()
