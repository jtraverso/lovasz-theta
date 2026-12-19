# Repository layout is fixed

See [REPOSITORY_STRUCTURE.md](REPOSITORY_STRUCTURE.md). Do not create new top-level folders or rename the `preprints/PAPER_*` directories. Files inside a released package (`preprints/PAPER_I` … `preprints/PAPER_IV`) are frozen: never edit them, not even links or manifests; a change requires a new edition. Old paths are resolved through `publication/PATH_MIGRATION_2026-12-13.json`. After any change, regenerate the repository manifest with `python3 scripts/verify_repository.py --write` and run `python3 scripts/verify_repository.py` and `python3 scripts/verify_series.py`.

# Publication standard

The author requires 100% Lean formalization of every mathematical claim presented as proved before a paper is released. Read publication/PUBLICATION_POLICY.md before changing publication status or preparing a release.

Do not equate a source freeze, a passing build, a declaration count, scalar certificates, or a standard-axiom audit with complete manuscript coverage. Match each proved statement's hypotheses and conclusion to compiled declarations, including graph reductions, adapters, and algorithmic guarantees. A partial success must remain explicitly partial.

Paper IV Preprint 1.0.2 is published (tag `paper-iv-v1.0.2`, DOI 10.5281/zenodo.25412164, concept DOI 10.5281/zenodo.25058092) with complete formal coverage of its proved claims; it only corrects attribution notices of 1.0.1 (tag `paper-iv-v1.0.1`, DOI 10.5281/zenodo.25058093), whose manuscripts it keeps byte-identical; its edition history is in publication/paper-iv/PAPER-IV-FORMAL-STATUS.md. Preserve the historical Preprint 1.0 tag and assets, whose Lean companion was partial. Any future paper (Paper V onward) must meet the same complete-formalization standard before release.

The release workflows run only on manual `workflow_dispatch`; do not add push, pull-request or tag triggers (the author has no GitHub Actions minutes).
