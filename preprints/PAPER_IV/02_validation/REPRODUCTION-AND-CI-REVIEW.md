# Reproduction and publication workflow review

Reviewed December 12, 2026. This record separates code review and preparation tests from a completed Lean rebuild or an official publication.

The CI implementation was reviewed independently of its construction against the final Lean audit command order. The delivered source manifest was also read directly: all 3,519 listed files and all 1,136 Lean modules are present, nine dependencies are pinned, and no local project object cache is included. The public source remains unchanged.

## Portable rebuild

The wrapper checks the source inventory, exact Lean version and compiler commit, resolved dependency revisions, and clean dependency sources. It fetches commits directly without `lake update`, places the pinned compiler on PATH, and builds in a fresh directory outside the delivered package. It enumerates every local Lean source, including audit tools and probes, rather than inferring completeness from the selected theorem roots.

The audit order matches `FREEZE-LEAN-REPORT-20261212.md`: all sources, explicit export-tool build, all-source provenance, selected audit, baseline compatibility, full census, catalog verification, public-proof client, catalog parts, aggregate export closure, and the selected manuscript client. Final `--check` invocations confirm that the provenance remains current.

The initial 13 bounded implementation checks are recorded in `ci/validation-results.json`. Their two runtime preparations used the actual pinned compiler and all nine dependency sources. They intentionally reported PREPARED, not PASS for compilation. No second full Lean build was claimed from those tests.

A separate review found that a correctly materialized catalog was treated as an extra source file. The final wrapper accepts such a file only when its path, size, and SHA-256 match `SOURCE-MANIFEST.json`; every other extra or changed file is rejected. Four focused cases and the final real-manifest check are recorded in `PORTABLE-MANIFEST-REVIEW.json`. The source freeze itself did not change.

## CI comparisons

CI reconstructs the two archives from their verified Git parts, runs package and archive verification before preparing Lean, then performs a fresh source build and both public-import clients. It compares the fresh counts, declaration kinds, coverage, and exact permitted axiom union with the frozen evidence. It does not require runtime-dependent logs or `.olean` hashes to equal those from another host. Each run's hashes must be internally consistent, and the distributed package must remain byte unchanged.

A failed proof, dependency download, memory limit, or timeout blocks publication. The workflow allows up to 360 minutes for the verification job. The current package's local formal gates have passed; remote CI has its own run record and is not inferred from this review.

## Publication guard

Pull requests and manual verification dispatches cannot enter the publication job. Publication requires a push to `main`, a successful verification job, and a checkout whose HEAD is exactly the event SHA. The publication script repeats the event/ref/SHA checks.

The target tag is `paper-iv-v1.0.1`. An existing tag pointing to a different commit is rejected. Existing assets must match exact names, sizes, and hashes. Missing assets may be added to an existing draft of the same edition; assets are never replaced with `--clobber`. A published release is only verified. The old `paper-iv-v1.0` tag is untouched.

Eight assets are staged: the two manuscript PDFs, two companion PDFs, the complete ZIP, the standalone formal-source ZIP, the distribution ZIP checksum, and the asset checksum manifest. The distribution ZIP is compared byte for byte with the checked-out package before staging. Asset preparation also invokes the materializer, so a fresh publishing checkout verifies and reconstructs the same archive bytes. The [transport record](ARCHIVE-TRANSPORT.md) explains the Git representation and its additional focused checks.

The remote publishing path was reviewed but has not been executed for this freeze. The author requested the candidate on a branch and reserved the merge to main for explicit approval.
