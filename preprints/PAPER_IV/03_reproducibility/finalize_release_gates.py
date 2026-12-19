#!/usr/bin/env python3
"""Bind the completed formal, semantic, editorial and document evidence."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('package', type=Path)
args = parser.parse_args()
root = args.package.resolve()
formal = root / '05_formalization/source/audit'
anchor = json.loads((root / 'release-links.json').read_text())['freeze_commit']

def read(path):
    return json.loads(path.read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

formal_names = ['FINAL-FREEZE-RECEIPT.json', 'ALL-SOURCE-COMPILE-RECEIPT.json',
                'OPTIMIZATION-COMPATIBILITY.json', 'EXPORT-CLOSURE-RECEIPT.json',
                'MANUSCRIPT-EXPORT-RECEIPT.json', 'export/kernel-export-receipt.json',
                'export/EXPORT-VERIFICATION.json', 'export/public-client-receipt.json']
receipts = {name: read(formal / name) for name in formal_names}
for name, receipt in receipts.items():
    if receipt['status'] != 'PASS':
        raise ValueError('Incomplete formal gate: ' + name)
evidence = [formal / name for name in formal_names]
names = ['MANUSCRIPT-COVERAGE.json', 'EXACT-REPLAY-20261212.json',
         'CERTO-REPLAY-20261212.json', 'CERTO-LEAN-SOURCE-COMPARISON.json',
         'PORTABLE-MANIFEST-REVIEW.json', 'TRANSPORT-INVARIANTS.json', 'ci/transport-validation.json', 'editorial/EDITORIAL-VERIFICATION.json',
         'editorial/COMPANION-VERIFICATION.json', 'PDF-RENDER-RECEIPT.json', 'PDF-VISUAL-QA.json',
         'EDITORIAL-FREEZE-RECEIPT.json', 'PDF-SPOT-REVIEW.json']
validation = {}
for name in names:
    path = root / '02_validation' / name
    receipt = read(path)
    expected_status = 'PASS_BOUNDED_TRANSPORT_VALIDATION' if name == 'ci/transport-validation.json' else 'PASS'
    if receipt['status'] != expected_status:
        raise ValueError('Incomplete delivery gate: ' + name + ' ' + receipt['status'])
    if name == 'ci/transport-validation.json' and (
            receipt['checks_passed'] != len(receipt['checks']) or
            any(check['status'] != 'PASS' for check in receipt['checks'])):
        raise ValueError('Incomplete bounded transport validation')
    evidence.append(path)
    validation[name] = receipt
if validation['editorial/EDITORIAL-VERIFICATION.json']['public_links_status'] != 'PASS':
    raise ValueError('Manuscript links are not final')
for row in validation['PDF-SPOT-REVIEW.json']['documents']:
    if sha(root / row['pdf']) != row['sha256']:
        raise ValueError('Spot-reviewed document changed')
selected = receipts['FINAL-FREEZE-RECEIPT.json']
export = receipts['EXPORT-CLOSURE-RECEIPT.json']
public = receipts['MANUSCRIPT-EXPORT-RECEIPT.json']
if selected['unique_endpoints'] != public['public_endpoints'] or public['missing_or_private_endpoints']:
    raise ValueError('A manuscript interface is not exposed')
pdfs = validation['PDF-RENDER-RECEIPT.json']['outputs']
if len(pdfs) != 4:
    raise ValueError('Expected four final PDFs')
for row in pdfs:
    if sha(root / row['pdf']) != row['pdf_sha256'] or sha(root / row['source']) != row['source_sha256']:
        raise ValueError('Rendered PDF and source do not match')
evidence.extend([root / '02_validation/SEMANTIC-DELTA-REVIEW.md',
                 root / '02_validation/REPRODUCTION-AND-CI-REVIEW.md',
                 root / '02_validation/ARCHIVE-TRANSPORT.md',
                 root / '02_validation/dependencies/DEPENDENCY-AUDIT.json',
                 root / '02_validation/dependencies/DOI-HTTP-CHECKS.json',
                 root / '02_validation/SOURCE-ANCHOR-RECEIPT.json',
                 root / '02_validation/THIRD-PARTY-NOTICES.json',
                 root / '02_validation/PUBLICATION-PRESENTATION-DECISION.md',
                 root / '02_validation/PUBLICATION-IDENTIFIERS.json',
                 root / '05_formalization/source/SOURCE-MANIFEST.json'])
audit = '''# Paper IV 1.0.2 — internal release audit

**Decision: PASS for the frozen candidate and author review.**

Edition date: December 19, 2026. Official release target: `paper-iv-v1.0.2`.
The author requested a branch candidate and reserved the merge to main for explicit approval.

## Edition 1.0.2

Preprint 1.0.2 incorporates the corrections recorded for the 1.0.1 release texts: the openai/math notice at the top of `BinaryOddMincut.lean`, `BinaryTerminalMincut.lean`, `BinaryRecursiveEval.lean` and `BinaryRecursiveInvariant.lean`; the two `BinaryBookPadded` declarations in the coverage row of Proposition 3.2; the vendor-licenses README pointing to the file headers and `NOTICE.md`; and the edition metadata. The manuscripts and formal companions are unchanged from Preprint 1.0.1 (byte-identical; their headers still read 1.0.1), so the document, rendering and bilingual checks below are those of 1.0.1. No statement, proof, equation, numbering or Lean declaration changes. The compile receipts of the four modules and of the modules that import them were refreshed from a clean CI compilation of every local source; the counts and gates below are unchanged from 1.0.1.

## Formal and semantic gates

| Gate | Result | Evidence |
|---|---|---|
| All local Lean sources | 1,136 strict passes | [All-source receipt](../05_formalization/source/audit/ALL-SOURCE-COMPILE-RECEIPT.json) |
| Selected interface | 625 endpoints: 541 theorems, 84 definitions | [Aggregate receipt](../05_formalization/source/audit/FINAL-FREEZE-RECEIPT.json) |
| Baseline preservation | All 606 old interfaces preserved; 19 added | [Compatibility](../05_formalization/source/audit/OPTIMIZATION-COMPATIBILITY.json) |
| Manuscript public access | 625 of 625 accessible from `import PaperIV` | [Public API](../05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md) |
| Exhaustive export | 35,526 declarations; 24,464 theorem-kind declarations | [Export closure](../05_formalization/source/audit/EXPORT-CLOSURE-RECEIPT.json) |
| Complete public-proof client | 18,513 public proof-valued declarations | [Client receipt](../05_formalization/source/audit/export/public-client-receipt.json) |
| Manuscript correspondence | 38 proved printed entries; one explicitly open conjecture | [Inventory](MANUSCRIPT-COVERAGE.md) and [semantic review](SEMANTIC-DELTA-REVIEW.md) |
| Allowed and observed axioms | `propext`, `Classical.choice`, `Quot.sound` | Aggregate and full-census receipts |

The selected dependency closure contains 1,017 local modules. The full source build contains 1,136, the classified census 1,129, and the public-root closure 1,079. Seven audit-tool or diagnostic modules are excluded from the mathematical census with recorded reasons; they still compile. The exhaustive proof index includes 6,261 private helpers with their original visibility. These counts include support libraries and generated declarations; they do not count distinct manuscript contributions.

The current source/object/dependency bindings were checked for every local module. Existing compilation receipts were reused only when those hashes remained current; changed files and affected descendants were recompiled. Eight direct import lines in seven support modules and obsolete diagnostic queries were repaired. Non-import theorem statements and proof bodies in those support modules stayed unchanged. The [final Lean report](../05_formalization/source/audit/FREEZE-LEAN-REPORT-20261212.md) records the repairs, exact compiler, logs, and reproduction order.

The semantic review preserves the complete closure's statement bodies and checks the new proof details: masked signed weights, actual book edge counts, auxiliary value budgets, the common denominator, execution trace, returned value, and the origin of 64. The full baseline map also covers unnumbered examples, tables, appendices, and structural assertions. Source scans and transitive axiom checks reject admitted proofs and extra mathematical axioms.

## Exact calculations and documents

All three supplementary exact programs passed. All nine Certo certificates passed using Certo 0.40.0. The three generated Lean identities match the compiled source byte for byte. These calculations supplement the Lean proofs; they are recorded separately in the exact-replay and Certo receipts.

Both manuscripts contain the same 1,517 mathematical expressions in the same order and the same 84 equation tags. The editorial checks preserve all mathematical tokens, the named statement headings, and the author sections. They verify the requested thin spaces and final Section 6 wording. Companion links are absolute public URLs at source commit `''' + anchor + '''`.

The four final PDFs passed compilation and visual review. Their Markdown, TeX, figures, layout inputs, link checks, page counts, and hashes are recorded in [the rendering receipt](PDF-RENDER-RECEIPT.json) and [visual QA](PDF-VISUAL-QA.json).

## Dependencies and publication metadata

Poisson I already has a public v1.0 release, and reference [12] now identifies that version and PDF. Paper IV contains the general contact and transcendence proofs required by Corollaries 5.4 and 5.5. The independent [dependency review](dependencies/DEPENDENCY-AUDIT.md) records the exact claims, source hashes, and public release evidence.

The public Zenodo and DataCite checks did not find registered records for the reserved Paper IV and Poisson identifiers. At the author's instruction, the final public documents include those already allocated DOI identifiers without temporary status labels, so approval and activation do not require editing the PDFs. The [presentation decision](PUBLICATION-PRESENTATION-DECISION.md) distinguishes the final document form from the actual registration state; the raw observations and response hashes remain unchanged.

## Integrity, reproduction, and release control

The source manifest, catalog-part index, package checksums, standalone source archive, and full distribution bind the delivered files. The archive builder verifies a fresh extraction byte for byte and reruns the package verifier there. `RELEASE-GATES.json` binds the exact formal, semantic, and document evidence; the distribution receipt records the final ZIP hash and verification result.

The Git tree stores both archives as bounded binary parts outside the preprint package. The materializer checks every part and the aggregate SHA-256 before atomically installing an archive; it rejects conflicting existing files. Both workflow jobs reconstruct the archives before verification or asset staging. The versioned release supplies the full ZIPs as ordinary download assets. The [archive transport record](ARCHIVE-TRANSPORT.md) documents this packaging choice; the final part manifest and reconstruction receipt live beside the distribution.

The [reproduction and CI review](REPRODUCTION-AND-CI-REVIEW.md) covers the complete audit order, dependency pins, and the publication guards. Preparation and negative-case tests do not claim another full Lean build. Remote CI has its own run record: it repeats the compilation from source in a fresh output directory and must pass before the workflow publishes anything.

Publication is restricted to a verified push to main after the author's approved merge. Pull requests and manual verification dispatches cannot publish. The publisher rejects conflicting tags or assets and never replaces old release files. The prior `paper-iv-v1.0` edition remains unchanged as a historical publication.
'''
(root / '02_validation/AUDIT.md').write_text(audit, encoding='utf-8', newline='\n')
documents = []
for folder in ['01_manuscript', '05_formalization']:
    for path in (root / folder).iterdir():
        if path.is_file() and path.suffix in {'.md', '.tex', '.pdf'}:
            documents.append(path)
documents.extend([root / 'README.md', root / 'RELEASE_NOTES.md', root / 'RESPONSE-TO-REVIEW.md',
                  root / 'CITATION.cff', root / 'VERSION.json', root / 'NOTICE.md', root / '02_validation/AUDIT.md'])
result = {'schema': 'paper-iv-release-gates-v1', 'status': 'PASS', 'version': '1.0.2',
          'decision': 'Frozen candidate ready for author review; official merge and release are separate',
          'source_anchor_commit': json.loads((root / '04_integrity/PROVENANCE.json').read_text())['source_anchor_commit'],
          'selected_endpoints': selected['unique_endpoints'], 'selected_kinds': selected['endpoint_kinds'],
          'public_manuscript_endpoints': public['public_endpoints'],
          'public_proof_client': export['public_proofs'], 'local_lean_sources': export['source_files'],
          'all_proved_manuscript_interfaces_public': True,
          'evidence_sha256': {p.relative_to(root).as_posix(): sha(p) for p in evidence},
          'document_sha256': {p.relative_to(root).as_posix(): sha(p) for p in documents},
          'remote_ci_status': 'Recorded by the separate GitHub Actions run; not inferred from local evidence',
          'publication_authorization_at_freeze': 'Reserved for the author-approved merge; not performed by this freeze'}
(root / '02_validation/RELEASE-GATES.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
print(json.dumps({k: v for k, v in result.items() if k not in ['evidence_sha256', 'document_sha256']}, indent=2))
