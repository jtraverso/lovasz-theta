#!/usr/bin/env python3
"""Replay the differential statement inventory for the 1.0.2 publication.

The semantic judgments are recorded in the baseline map and the independent
delta review. Exact text preservation and the interface compatibility gate
make their provenance checkable; text comparison is not itself a Lean proof.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# Preprint 1.0.2 correction to the row of Proposition 3.2 (see
# publication/paper-iv/PAPER-IV-1.0.1-ERRATA.md, item 2): the release also proves
# the padded binary book oracle in Mathlib's Turing.TM2 model. The historical
# baseline map is unchanged; the addition is applied here and recorded below.
ROW_ADDITIONS = {
    'Proposición 3.2': ('`BookPairInputMachineAudit` |',
                        '`BookPairInputMachineAudit`; `BinaryBookPadded.run_computes`, `run_realized` (modelo `Turing.TM2` de Mathlib mediante `PolyComputes` de openai/math) |'),
}
BASE = ROOT / '02_validation/semantic-baseline'
HEADINGS = re.compile(r'^\*\*((?:(?:Main )?Theorem|Lemma|Proposition|Corollary|Example|Conjecture)\s+'
                      r'([A-C](?=\s|\()|(?:[A-D]|[1-7])\.\d+)[^\n]*?)\*\*', re.M)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blocks(text):
    matches = list(HEADINGS.finditer(text)); result = []
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        fragment = text[match.end():end]
        cuts = [m.start() for m in re.finditer(r'^\*\*Proof(?:\.|\b)|^#{1,3}\s', fragment, re.M)]
        if cuts:
            end = match.end() + min(cuts)
        body = text[match.start():end].strip()
        result.append({'id': match.group(2), 'heading': match.group(1),
                       'body': body, 'body_normalized_sha256': hashlib.sha256(re.sub(r'\s+', '', body).encode()).hexdigest(),
                       'open': match.group(1).startswith('Conjecture')})
    return result


def expected_label(statement):
    spanish = {'Theorem': 'Teorema', 'Lemma': 'Lema', 'Proposition': 'Proposición',
               'Corollary': 'Corolario', 'Example': 'Ejemplo'}
    kind = statement['heading'].split()[0]
    return spanish.get(kind, kind) + ' ' + statement['id']


def main():
    manuscript = ROOT / '01_manuscript/paper-iv-preprint-1.0.1-en.md'
    baseline = BASE / 'formal-closure-en.md'
    mapping = BASE / 'FINAL-MANUSCRIPT-COVERAGE-20261211.md'
    rows = [line for line in mapping.read_text().splitlines() if line.startswith('| ')]
    before, after = blocks(baseline.read_text()), blocks(manuscript.read_text())
    if [(r['id'], r['body_normalized_sha256']) for r in before] != [(r['id'], r['body_normalized_sha256']) for r in after]:
        raise ValueError('A printed statement changed; renew the semantic correspondence review')
    for statement in after:
        number = statement['id']
        if statement['heading'].startswith('Main '):
            found = [row for row in rows if row.startswith('| Teorema principal ' + number + ' |')]
        elif statement['open']:
            found = [row for row in rows if row.split('|')[1].strip().startswith('§7: Conjetura ' + number)]
        else:
            spanish = {'Theorem': 'Teorema', 'Lemma': 'Lema', 'Proposition': 'Proposición',
                       'Corollary': 'Corolario', 'Example': 'Ejemplo'}
            kind = statement['heading'].split()[0]
            expected = spanish[kind] + ' ' + number
            found = [row for row in rows if row.split('|')[1].strip() == expected]
        if found and expected_label(statement) in ROW_ADDITIONS:
            old, new = ROW_ADDITIONS[expected_label(statement)]
            assert found[0].count(old) == 1
            found = [found[0].replace(old, new)]
        statement['coverage_reference'] = found[0] if found else None
        if not statement['open'] and not found:
            raise ValueError('Missing semantic map entry: ' + statement['heading'])
    proved = sum(not row['open'] for row in after)
    if proved != 38 or len(after) - proved != 1:
        raise ValueError('Unexpected statement inventory')
    source = ROOT / '05_formalization/source'
    compatibility = json.loads((source / 'audit/OPTIMIZATION-COMPATIBILITY.json').read_text())
    public = json.loads((source / 'audit/MANUSCRIPT-EXPORT-RECEIPT.json').read_text())
    if compatibility['status'] != 'PASS' or public['status'] != 'PASS' or public['public_endpoints'] != 625:
        raise ValueError('Baseline interface preservation or public access gate is incomplete')
    delta = ROOT / '02_validation/SEMANTIC-DELTA-REVIEW.md'
    if not delta.is_file():
        raise ValueError('Missing independent delta review')
    result = {'status': 'PASS', 'edition': '1.0.2', 'proved_entries': proved, 'open_entries': 1,
              'baseline_statement_bodies_preserved': True,
              'method': 'Independent delta review; exact preservation of printed statement bodies; preserved baseline interface types and public client verification',
              'counts_are_not_distinct_result_counts': True,
              'inputs': {p.relative_to(ROOT).as_posix(): sha(p) for p in [manuscript, baseline, mapping, delta,
                  source / 'audit/OPTIMIZATION-COMPATIBILITY.json', source / 'audit/MANUSCRIPT-EXPORT-RECEIPT.json']},
              'row_additions_1_0_2': {label: {'after': old, 'replacement': new} for label, (old, new) in ROW_ADDITIONS.items()},
              'statements': after}
    target = ROOT / '02_validation/MANUSCRIPT-COVERAGE.json'
    target.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8', newline='\n')
    table = '# Manuscript statement coverage — Preprint 1.0.2\n\n'
    table += ('The 38 proved entries include three main-theorem summaries and one numbered example; they are not a count of independent new results. '
              'Conjecture 7.1 is listed separately. The preserved baseline map also covers unnumbered examples, tables, structural facts in Section 7, and the appendices.\n\n'
              'All 625 selected Lean interfaces are public and were checked through `import PaperIV`. '
              'Their exact types and source links are in [the manuscript API](../05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md). '
              'The complete proof catalog, including support libraries and private helpers with their original visibility, is [THEOREMS.md](../05_formalization/source/audit/export/THEOREMS.md).\n\n'
              'See the [independent delta review](SEMANTIC-DELTA-REVIEW.md) and [historical full semantic map](semantic-baseline/FINAL-MANUSCRIPT-COVERAGE-20261211.md).\n\n'
              '| Printed statement | Status | Correspondence |\n|---|---|---|\n')
    for row in after:
        correspondence = row['coverage_reference'].split('|')[2].strip() if row['coverage_reference'] else 'Explicit conjecture'
        table += '| ' + row['heading'] + ' | ' + ('OPEN' if row['open'] else 'COVERED / PUBLIC') + ' | ' + correspondence + ' |\n'
    (ROOT / '02_validation/MANUSCRIPT-COVERAGE.md').write_text(table, encoding='utf-8', newline='\n')
    print(json.dumps({'status': 'PASS', 'proved_entries': proved, 'open_entries': 1, 'public_endpoints': 625}))


if __name__ == '__main__':
    main()
