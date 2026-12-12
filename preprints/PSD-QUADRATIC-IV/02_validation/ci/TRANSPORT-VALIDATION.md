# Paper IV archive transport and CI integration

All **21 bounded checks passed**. The four integration files are final and ready to copy from this staging directory to the same relative paths in the official repository:

- `.github/scripts/materialize-paper-iv-archives.py` — new.
- `.github/scripts/prepare-paper-iv-assets.py` — automatically materializes both ZIPs before checking and staging assets.
- `.github/scripts/publish-paper-iv-release.py` — expects eight assets, including the formal ZIP.
- `.github/workflows/paper-iv-release.yml` — materializes before `verify_package.py`; both event path filters include the materializer and the archive-parts generator.

`CHANGES.json` records before/after script hashes. `TRANSPORT-CI.patch` contains the complete integration diff. The deterministic archive-parts generator is supplied separately by the root agent and is not modified here.

## Materializer review

The proposal's concatenation is correct. Its three concrete gaps were fixed: the manifest itself could be a symlink; an internal symbolic-link ancestor could redirect a declared path; an already valid ZIP could skip verification of broken or missing repository parts.

The revised program opens directories relative to the checkout's file descriptor with `O_DIRECTORY` and `O_NOFOLLOW`. Files must be regular, and `O_NONBLOCK` prevents a FIFO masquerading as a part from blocking a read. Parts are restricted to the fixed transport directory, expected archive basename and ordered `.part001`, `.part002`, etc. Schema, destination inventory, positive integer byte counts, total sizes, SHA-256, the 8 MiB per-part limit and optional Git blob identifiers are checked.

Every part is verified even when its completed archive is present. Both absent ZIPs are fully staged and verified before installing either. Each installation is an atomic hard link without replacement; a concurrent existing destination is accepted only if its bytes match. Temporary files and descriptors are cleaned up. Files and destination directories are fsynced. Atomicity is per ZIP: an I/O failure during the second installation may leave the first complete ZIP installed, while the command fails and the publication gate remains closed.

Both `--repo-root` and `--repository-root` are supported. No ZIP member is extracted.

## Assets and publication

The asset set is exactly four PDFs, the complete preprint ZIP, the formal ZIP, the complete ZIP's `.zip.sha256` sidecar, and `SHA256SUMS`. The latter covers the other seven files. Full ZIP membership and member bytes remain checked against the materialized package.

The workflow still permits publication only after successful verification of a `push` to `refs/heads/main`. The publisher independently enforces the same event/ref rule and verified commit. PRs, dispatches and non-main pushes cannot publish. Verification retains read-only repository permissions; write permission remains limited to the publication job. Existing tags or assets are never replaced.

## Bounded evidence

The receipt is `validation/TRANSPORT-CI-VALIDATION.json`; the test source and captured output are `validation/test_transport.py` and `validation/transport-tests.log`.

Checks cover reconstruction and unchanged-file idempotence; same-size corrupt and missing parts; corruption despite existing valid ZIPs; incompatible final archive hashes; invalid size and path records; symbolic manifests, parts and ancestors; conflicting existing and concurrently created ZIPs; cleanup after failures; automatic eight-asset preparation and seven checksums; rejection of a changed formal asset; PR/dispatch/non-main guards before any external command; workflow YAML and Bash syntax, event paths and materialization order; and both CLI aliases.

All dynamic archive/PDF fixtures are synthetic. The receipt binds only scripts, test source and synthetic-test output. It contains **no production ZIP hash**, avoiding a circular dependency when the receipt is included in the full distribution. The final production archive reconstruction must be recorded separately outside the ZIP, as planned in `distributions/PSD-QUADRATIC-IV/ARCHIVE-TRANSPORT-VALIDATION.json`.

An independent read-only review of the revised materializer found no remaining concrete blocker. No new Lean build, remote command, GitHub publication or official-checkout mutation occurred. Formal sources, manuscripts and PDFs were not modified.
