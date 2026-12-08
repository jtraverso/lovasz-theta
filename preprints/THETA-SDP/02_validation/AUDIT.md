# Release audit / Auditoría de liberación · Paper I 1.0.1

**PASS · 2026-12-08.** The table records the checks for this edition. The author authorized publication of the verified package and confirmed CC BY 4.0 for the articles and figures and Apache 2.0 for the original code.

| Check / Control | Result | Evidence / Evidencia |
|---|---|---|
| Distribution | PASS | Two works × two languages × three formats. Twelve primary files plus the figure, source freeze, numerical evidence, and reproduction materials. |
| Mathematical continuity | PASS | The 31 numbered results and 77 equation labels agree with the 1.0 manuscript. Figure 1 follows from the two Schur complements for the displayed diagonal. |
| Bilingual correspondence | PASS | Identical sequence of mathematical expressions in the English and Spanish manuscripts after normalization of explanatory words in math mode. The 77 equation labels match in order. |
| Formal coverage | PASS | All 153 distinct declaration names are present in each companion. The main manuscript contains one scope paragraph, while the companion gives hypotheses, theorem mappings, proof-engineering details, and build instructions. |
| Historical Lean verification | PASS | Lean 4.36.0 built the frozen source in [run 48111519891](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891). All 153 outputs are exactly `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` in the dependency lists. |
| Current source-freeze verification | PASS | The 43 original files in the source ZIP match the frozen Git blobs. Dependency pins, all 153 source queries, and their exact stored outputs were rechecked for 1.0.1. [Source evidence](../05_formalization/SOURCE.md) |
| Computational reproduction | PASS | 47 numerical instances, including 504 sign corners across six cycles. [Methods and values](NUMERICAL.md) |
| Bibliography and classification | PASS | All 18 main references are cited in each language. The formal sources have their own companion bibliography. The official [MSC2020 classification](https://msc2020.org/MSC_2020.pdf) gives 15A83, “Matrix completion problems.” The journal record and [institutional record](https://ir.cwi.nl/pub/18609/) agree on Laurent–Varvitsiotis; its [DOI](https://doi.org/10.1016/j.orl.2011.09.003) is recorded in both bibliographies of the main paper. |
| Editorial standard | PASS | Family acknowledgment in both editions, author's AI disclosure identifying Claude's mathematical and editorial audit, DOI field, series navigation and citations, bilingual download table, and separate manuscript/code licenses. |
| Typography | PASS | Four new A4 PDFs from XeLaTeX. Manuscripts 30 pages (EN) and 32 (ES); companions 6 (EN) and 7 (ES). All 75 pages inspected. Both main PDFs include Figure 1 on page 17. All equation labels found, no undefined references, missing glyphs, or overfull lines in final outputs. |
| Archive organization | PASS | Nine historical axiom transcripts in `04_integrity/history/`. The current 153-declaration transcript stands alone in the parent directory. Both language templates are used. |
| File integrity and delivery | PASS | The release checker verifies the inventory and SHA-256 digests of the distribution. The extracted ZIP was checked with the same verifier. The detached ZIP digest accompanies the release. |

## Provenance and reproduction

The author supplied the mathematical and packaging reviews. This edition rechecked code identity and audit output against the existing Lean run and compiled the publication PDFs. A fresh local Lean run was not part of the 1.0.1 editorial freeze. The chordal formalization covers simplicial elimination; the general results of §§11.3–11.4 are mathematical proofs in the manuscript.

The bilingual release layout follows [Poisson matchings](https://github.com/jtraverso/poisson-matchings/tree/v1.0) and [generalized Mycielski graphs](https://github.com/jtraverso/generalized-mycielski-theta/tree/v1.0). The series index follows the [clique partitions and chordal structure series](https://github.com/jtraverso/erdos-81-chordal-clique-partitions).

From the extracted distribution, run `python3 03_reproducibility/verify_release.py`. To rebuild the publication documents, run `python3 03_reproducibility/build_publications.py` with Pandoc, XeLaTeX, Latin Modern, and English and Spanish TeX support. Rebuilding the mathematical code is documented in the companion. The audit concerns this edition's mathematical, formal, editorial, and packaging evidence. Each hosting service records its own publication status separately.
