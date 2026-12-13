# Paper IV · Preprint 1.0.1 — editorial freeze

**Status: PASS.** English and Spanish publication files are prepared for the author's merge decision. This internal report records editorial and PDF checks; the Lean audit receipts identify the formal verification scope separately.

## Deliverables

| Document | Pages | Mathematical expressions preserved in rendering |
|---|---:|---:|
| English manuscript | 49 | 1,517 |
| Spanish manuscript | 51 | 1,517 |
| English formal companion | 4 | 22 |
| Spanish formal companion | 5 | 22 |

The Markdown, generated TeX and PDF files are in `01_manuscript/` and `05_formalization/`. Exact hashes are recorded in `EDITORIAL-FREEZE-RECEIPT.json` and `PDF-RENDER-RECEIPT.json`. The formal-companion links point to immutable public source commit `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1` of `jtraverso/lovasz-theta`. The Repository header points to the complete publication folder at the final version tag `paper-iv-v1.0.1`.

## Applied editorial changes

- Section 6 ends with the statement that the audit records source and compiled-object hashes. The redundant final sentence about the open questions has been removed in both languages.
- The English extraction sentence is exactly: “The companion verifies computability of this extraction without bounding its running time.” The Spanish text states the same scope directly.
- Both manuscript headers identify Preprint 1.0.1 and December 12, 2026, and display the assigned Paper IV DOI with a neutral `DOI:` label. Private-review labels have been removed.
- The formal-companion links in the manuscripts are absolute URLs pinned to the public source commit. Relative source links inside the companion Markdown are resolved to the same commit when the companion PDFs are rendered.
- Reference [12] includes the Poisson DOI with a neutral bibliographic label, together with its publicly available Preprint 1.0 PDF and versioned GitHub release.
- The denominator bound in the proof of Theorem 3.4 now refers explicitly to `UnifiedPSD.BookValueScale.value_bits` and the fixed rational formulas of the two-leaf oracle.

## DOI metadata and release state

At the author's request, the manuscripts carry their final DOI metadata so that release activation will not require another document edit: Paper IV uses `10.5281/zenodo.25058093`, and reference [12] uses `10.5281/zenodo.24954502`. These neutral identifiers do not assert that the deposits have already been activated. The prepublication checks established that the identifiers were reserved and were not yet resolving publicly. Publication activation and merge remain controlled by the release workflow and the author's approval. Operational status belongs in this internal record and the release audit, not in the finished manuscripts.

The companion Markdown already frozen in source commit A has not been changed to add DOI metadata.

## Mathematical and source integrity

The editorial comparison preserves all 1,517 mathematical expressions and all 84 equation tags in each manuscript. The mathematical-expression sequences of the two language versions agree. Named statement headings, acknowledgments and the use-of-AI sections remain unchanged. The companion comparison also preserves its mathematical expressions.

The literal LaTeX spacing commands requested for Lemmas 2.6 and 3.1, Theorems 4.3 and 4.7, equations (C.4) and (C.8), and Appendix D.1 are intact. Equation (C.4) contains the intended comma followed by `\;`; it contains no accidental literal semicolon. Bibliographic styling, the unnumbered raw-and-convexified-retention remark and the Nuti–Vondrák journal details remain intact.

The formal-companion counts were populated from the actual frozen receipts: 625 selected endpoints, comprising 541 theorems and 84 definitions. The manuscript public-import receipt verifies those 625 endpoints. The separate complete declaration catalog includes reused libraries, and its much larger counts are not presented as counts of manuscript statements. The two final companion Markdown files remain byte-for-byte identical to the versions supplied for public source commit A.

## PDF and visual checks

All four PDFs compiled with no overfull boxes, missing glyphs, undefined control sequences or unresolved references detected by the renderer. Mathematical expressions and equation tags were checked against the generated TeX. Every external PDF link uses an absolute HTTP(S) or mail URI; no relative file launch or remote-file action remains. This is a PDF link-format check, not a claim that every cited external service was independently re-audited.

All 100 manuscript pages were inspected in contact sheets. Full-page inspection covered both title pages, the denominator-bound argument, Section 6, equation (C.4), equation (C.8), and the new flow/cut argument in Appendix D.1. All nine companion pages were inspected at full size. The observed page numbers and image hashes are recorded in `PDF-VISUAL-QA.json`; the images are delivered in `visual/` and `visual/pages/`.

Two typesetting issues found during inspection were corrected in the renderer, without changing the frozen companion Markdown: a discretionary break that stranded a sentence-ending period in the English companion, and an orphan first line of the final Spanish companion paragraph. The corrected pages were inspected again. The final DOI metadata was then rendered and its affected manuscript pages inspected. No unresolved visual defect was observed.

The final Repository-header URI adjustment changes only the invisible link destination. All 109 rendered pages were compared with the inspected edition at raster scale 1.4 and remained identical. `editorial/REPOSITORY-LINK-RASTER-COMPARISON.json` records the page-level pixel hashes.

## Reproduction

`scripts/apply_editorial_changes.py --require-final-links` reproduces the manuscript edits from `source-baseline/` and `release-links.json`. `scripts/finalize_companions.py --formal-root <frozen-source-directory>` populates and checks the companions against the Lean receipts. The release's source README supplies the complete formal-audit sequence.

`scripts/prepare_publication_tex.py`, followed by `scripts/render_publication.py`, builds the four PDFs. `scripts/render_visual_review.py` regenerates the page images and a pending visual-review record. Regeneration intentionally requires a fresh visual review; it does not assert that a human inspection has occurred.

The publication files are prepared on the release branch. Merge and official publication remain subject to the author's approval.
