# Repository structure

Each paper uses the same five-part publication layout under `preprints/PAPER_I` … `preprints/PAPER_IV`:

- `01_manuscript/`: bilingual Markdown, TeX and PDF manuscripts with their figures.
- `02_validation/`: internal audit, semantic and bilingual checks, rendering and review records.
- `03_reproducibility/`: build and verification scripts, layout files and reproduction instructions.
- `04_integrity/`: hashes and freeze records of the paper and its evidence.
- `05_formalization/`: the bilingual formal companion and the frozen Lean sources or source archive.

Each package also carries its `README.md`, `CITATION.cff`, `LICENSE`, `LICENSE.md`, `NOTICE.md` and `RELEASE_NOTES.md`. The packages are frozen: their files are byte-identical to the release tags `paper-i-v1.0.1`, `paper-ii-v1.0`, `paper-iii-v1.0` and `paper-iv-v1.0.1`. A change inside a package requires a new edition. `PAPER_IV` also keeps, at its top level, the extra members of its frozen 1.0.1 edition: `RESPONSE-TO-REVIEW.md`, `VERSION.json`, `release-links.json`, `scripts/` (editorial scripts) and `source-baseline/` (historical editorial inputs). They are listed in its `04_integrity/SHA256SUMS.txt` and belong to the edition, so they stay inside the package. The BibTeX entries of the four papers are collected in the root `CITATION.md` so that the packages stay unchanged.

| Path | Contents |
|---|---|
| `README.md`, `CITATION.md`, `CITATION.cff`, `LICENSE.md` | Series overview, citations and licenses. |
| `PUBLICATION_INDEX.json` | Machine-readable index: paths, tags, commits, package trees, DOIs, release assets and Palomar status. |
| `REPOSITORY_STRUCTURE.md`, `manifest_sha256.txt` | This description and the SHA-256 of every tracked file. |
| `AGENTS.md` | Rules for automated maintainers. |
| `preprints/` | `README.md` (series index) and `PAPER_I` … `PAPER_IV`. |
| `archives/` | Release ZIPs and checksums consumed by the Paper III and IV workflows, the Paper IV archive parts, and distribution records. |
| `publication/` | Publication policy, the path migration table, the Paper IV edition history (`paper-iv/`) and the Paper IV 1.0.1 publication receipts (`paper-iv-v1.0.1/`). |
| `scripts/` | Repository verifiers (`verify_series.py`, `verify_repository.py`) and `series_paths.py`. |
| `.github/` | Release workflows (manual runs only) and their helper scripts. |

There is no Lean project at the root. The Lean formalization of Lovász's bound on the Shannon capacity that lived here until 13 December 2026 is now [jtraverso/lovasz-shannon-capacity](https://github.com/jtraverso/lovasz-shannon-capacity). The Lean projects registered in Palomar for Papers I and II are on the branches `palomar/paper-i` and `palomar/paper-ii`; Paper III's is in [jtraverso/psd-powered-images](https://github.com/jtraverso/psd-powered-images).

## Path changes of 13 December 2026

| Before | Now |
|---|---|
| `preprints/THETA-SDP/` | `preprints/PAPER_I/` |
| `preprints/PSD-EDMONDS-II/` | `preprints/PAPER_II/` |
| `preprints/PSD-QUADRATIC-III/` | `preprints/PAPER_III/` |
| `preprints/PSD-QUADRATIC-IV/` | `preprints/PAPER_IV/` |
| `preprints/PAPER-IV-FORMAL-STATUS.md` | `publication/paper-iv/PAPER-IV-FORMAL-STATUS.md` |
| `preprints/catalog.json` | `PUBLICATION_INDEX.json` |
| `PUBLICATION_POLICY.md` | `publication/PUBLICATION_POLICY.md` |
| `distributions/` | `archives/` (subdirectories keep their names) |

Each package directory moved whole: its Git tree is identical to the tree of the package at its release tag, recorded as `package_tree` in [`publication/PATH_MIGRATION_2026-12-13.json`](publication/PATH_MIGRATION_2026-12-13.json). The frozen manifests and verifiers inside the packages use package-relative paths and work in place. The table maps every old path, and each old package directory and `distributions/` keeps a single `README.md` pointing to the new location. The series indexes and READMEs that moved were updated; every other moved file kept its bytes. The frozen Paper IV archive-parts manifest still records old repository paths, which `.github/scripts/materialize-paper-iv-archives.py` resolves through the table. The release tags keep the original paths.

## Verification

- `python3 scripts/verify_series.py` checks that each package tree equals its release tag and runs each paper's unchanged verifier in place (`verify_release.py` for Papers I–III, `verify_package.py` for Paper IV). Paper IV needs `pandoc` and its formal archive, reassembled with `python3 .github/scripts/materialize-paper-iv-archives.py --repo-root .` (POSIX).
- `python3 scripts/verify_repository.py` checks `manifest_sha256.txt`, the path migration (targets present, old locations reduced to their stubs) and every local path of the current editions in `PUBLICATION_INDEX.json`.
- Each verifier can also be run directly, for example `python3 preprints/PAPER_IV/03_reproducibility/verify_package.py`.

None of these checks invokes Lean. Each package's `03_reproducibility/` gives the Lean rebuild with its pinned toolchain.

## Workflows

The author has no GitHub Actions minutes. The three release workflows in `.github/workflows/` (`paper-ii-release.yml`, `paper-iii-release.yml`, `paper-iv-release.yml`) are triggered only by `workflow_dispatch`: no push, pull request, merge or tag starts them. Run them manually from the Actions tab only when a fresh CI reproduction is wanted. The Paper IV publication job runs only on a push to `main`, so a manual run of that workflow verifies but never publishes. All four releases are already published.

## manifest_sha256.txt

`manifest_sha256.txt` holds one `<sha256>  <path>` line for every file tracked by Git (`git ls-files`), except the manifest itself, sorted by path, with LF line endings. It is regenerated with `python3 scripts/verify_repository.py --write` after the other changes are staged, and checked with `python3 scripts/verify_repository.py`. The `.gitattributes` rule `* -text` keeps every checkout byte-identical to the stored files.

## Fixed layout

This layout is fixed. Do not create new top-level directories, rename the `PAPER_*` directories, or edit files inside a released package. A new paper is added as the next `preprints/PAPER_*` directory with the same five parts, and is registered in `PUBLICATION_INDEX.json`, `preprints/README.md`, the root `README.md` and `CITATION.md`.
