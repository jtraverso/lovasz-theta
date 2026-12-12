# CI and reproduction preparation — Paper IV 1.0.1

**Ready for integration. Thirteen bounded local checks passed.** This preparation task did not run the full Lean build, dispatch a workflow, publish a release, move a tag, merge a branch, or modify the official checkout.

## Deliverables

| Staged file | Destination in the official repository |
| --- | --- |
| .github/workflows/paper-iv-release.yml | .github/workflows/paper-iv-release.yml |
| .github/scripts/prepare-paper-iv-assets.py | .github/scripts/prepare-paper-iv-assets.py |
| .github/scripts/publish-paper-iv-release.py | .github/scripts/publish-paper-iv-release.py |
| 03_reproducibility/rebuild_formal.py | preprints/PSD-QUADRATIC-IV/03_reproducibility/rebuild_formal.py |

The validation directory contains isolated fixtures and receipts. Do not copy those fixtures into the publication package.

## Verification and publication

Verification runs on relevant pushes to main, pull requests targeting main, and workflow_dispatch. It has read-only repository permissions, a 360-minute budget, and the original action commit pins. Publication requires a successful verification job and a push event on main. Pull requests and manual dispatches cannot publish; the publisher independently enforces this event/ref check and checks the exact checkout commit.

The target tag is paper-iv-v1.0.1. An existing tag must resolve to the verified commit. No tag is moved or deleted. Existing published assets are checked without mutation. A draft may receive only missing files after all existing files match. Duplicate names, unexpected assets, conflicting bytes or a different commit stop publication. Uploads do not use clobber. The complete release is downloaded and checked before a draft becomes public, then rechecked afterward.

Assets are exactly the English and Spanish 1.0.1 manuscript PDFs, both companion PDFs, psd-quadratic-paper-iv-v1.0.1.zip, its .zip.sha256 sidecar, and SHA256SUMS. The checksum manifest covers the other six files. The asset preparer compares the complete ZIP inventory, each member size and every member's bytes against the checked-out package.

## Fresh reproduction and command order

The wrapper verifies the exhaustive SOURCE-MANIFEST.json inventory and hashes and copies the source into an empty output directory outside the package. It creates a runtime link only inside that output. The compiler and dependency caches remain external.

Lean is fixed to 4.35.0-rc3, compiler commit 470d5ce1400764999581fd26d5d72b00d990b0f4. Mathlib is c55e6e786f49471c72fbddbec5415808896aec1e. All nine dependency revisions and clean tracked sources are checked. New dependencies are fetched at the exact manifest commits; lake update is not used because inherited inputRev values include moving branches. Only external dependency objects may be reused.

Every local Lean module is enumerated and compiled, including diagnostics and audit tools outside the mathematical census. The observed inventory has 1,136 modules. The earlier root-only plan omitted PaperIVAuditTools; this plan includes it.

The final order incorporates the formal-audit agent's confirmed immutable snapshot:

1. build_selected.py for every local module.
2. export_run.py build, fixing the export tool object before provenance snapshots.
3. verify_all_sources.py.
4. verify_final_freeze.py.
5. verify_optimization_compatibility.py.
6. export_run.py export.
7. export_verify.py.
8. export_run.py client.
9. prepare_catalog_parts.py.
10. verify_export_closure.py.
11. verify_manuscript_exports.py.
12. verify_all_sources.py --check.
13. verify_optimization_compatibility.py --check.
14. verify_export_closure.py --check.
15. verify_manuscript_exports.py --check.

Only a fully successful run writes verification-receipt.json with status PASS. Prepare-only produces the distinct PREPARED status and no PASS receipt. Later failures write verification-failure.json with publication_gate CLOSED. Every supplied module's strict receipt, source hash, object hash and local dependency object hashes must remain current.

CI compares the fresh all-source, selected endpoint, exhaustive export and public manuscript endpoint results against the frozen receipts. It checks the exact three-axiom union and reruns the package verifier against the unchanged distribution. The mathematical census remains distinct from the number of manuscript statements.

## Validation evidence

The machine-readable results, deliverable hashes and hashes of the reviewed gate scripts are in validation/validation-results.json.

Thirteen bounded checks passed:

- Python syntax for all three scripts.
- Workflow triggers, push-only publication guard, token permissions, unchanged action pins and Bash syntax of all run blocks.
- Isolated prepare-only fixture using the real compiler and nine pinned dependency caches: unchanged input, no local compiled object directory, no PASS receipt.
- Changed frozen source rejected.
- Extra unmanifested source rejected.
- Wrong Lean toolchain pin rejected.
- Output inside the frozen package rejected.
- All-source enumeration includes PaperIVAuditTools and all 1,136 supplied modules.
- Valid exact archive fixture accepted and seven release files staged.
- Same-size changed ZIP member rejected despite a valid outer ZIP checksum.
- Extra ZIP member rejected.
- Dispatch, pull-request and non-main push publication attempts rejected before any GitHub API call.
- Final revised wrapper syntax, supplied check-mode support and a second real-toolchain prepare-only run passed after adding the explicit tool-build/all-source/final-check sequence.

The fixture PDFs contain synthetic bytes to test archive identity; these checks do not validate the real manuscript PDFs. The network cache download and successful remote publication path were reviewed but not executed. The large formal build remained exclusively under the formal-audit agent. The final report received from that agent records all gates passing; this preparation task does not independently claim a second full build.

## Resource failures

Timeout, out-of-memory, download errors, proof failures and export failures block publication. A saved receipt is not substituted for a missing successful CI gate. If the hosted runner is too small, run the same source build and gates on a sufficiently sized runner before publication, retaining all checks and the push-only publication condition. Manual workflow dispatch remains verification-only.

Fresh reproduction requires Python 3.11 or later and a new empty output directory:

~~~bash
python3 preprints/PSD-QUADRATIC-IV/03_reproducibility/rebuild_formal.py \
  --get-cache --jobs 2 --output-dir /tmp/paper-iv-fresh
~~~

Existing dependency cache, preparation only:

~~~bash
python3 preprints/PSD-QUADRATIC-IV/03_reproducibility/rebuild_formal.py \
  --prepare-only \
  --lean-prefix /absolute/path/to/lean-4.35.0-rc3-linux \
  --dependency-cache /absolute/path/to/.lake/packages \
  --output-dir /tmp/paper-iv-prepared
~~~

