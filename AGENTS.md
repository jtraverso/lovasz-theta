# Repository layout is fixed

See [REPOSITORY_STRUCTURE.md](REPOSITORY_STRUCTURE.md). Do not create new top-level folders or rename the `preprints/PAPER_*` directories. Files inside a released package (`preprints/PAPER_I` … `preprints/PAPER_IV`) are frozen: never edit them, not even links or manifests; a change requires a new edition. Old paths are resolved through `publication/PATH_MIGRATION_2026-12-13.json`. After any change, regenerate the repository manifest with `python3 scripts/verify_repository.py --write` and run `python3 scripts/verify_repository.py` and `python3 scripts/verify_series.py`.

# Publication standard

The author requires 100% Lean formalization of every mathematical claim presented as proved before a paper is released. Read publication/PUBLICATION_POLICY.md before changing publication status or preparing a release.

Do not equate a source freeze, a passing build, a declaration count, scalar certificates, or a standard-axiom audit with complete manuscript coverage. Match each proved statement's hypotheses and conclusion to compiled declarations, including graph reductions, adapters, and algorithmic guarantees. A partial success must remain explicitly partial.

Paper IV's current correction status is recorded in publication/paper-iv/PAPER-IV-FORMAL-STATUS.md. Completing Paper IV and regularizing its publication takes priority over beginning Paper V. Preserve the historical published tag and assets while preparing the corrected formalization and its complete coverage evidence.
