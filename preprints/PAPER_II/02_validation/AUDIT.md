# Paper II · Edition audit / Auditoría de la edición

Juan Pablo Traverso Gianini · Preprint 1.0 · 2026-12-08

**Edition audit / Auditoría de esta edición — PASS.**

| Check / Control | Result | Evidence / Comprobante |
|---|---|---|
| Approved manuscript and translation | PASS | The final author-reviewed revision preserves the numbered mathematical results of English 0.6. The two publication manuscripts have identical mathematical streams, allowing translation inside mathematical text; the additional minimum-rank proof uses (3.3) and Cauchy–Schwarz. The four scalar factorizations and the example on the four-vertex path have separate exact checks. |
| Lean build | PASS | The certified [build job](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956/job/147811798249) completed 8,981 jobs. Its [machine-readable record](../04_integrity/lean-ci.json) identifies the commit, the toolchain, and the successful audit step. |
| Formal sources | PASS | All 29 archived files belong to the certified Git tree. The 24-module import closure includes seven historical Edmonds modules. [Verification and rebuild instructions](../05_formalization/SOURCE.md) |
| 72 named declarations | PASS | Each audited name appears once in the [transcript](../04_integrity/axiom-audit-72.txt). Exactly 71 report three axioms. The printed dependencies for `twoLeafStar_noTriangle` are `propext` and `Quot.sound`. |
| Bilingual formal companions | PASS | Both list the 72 names by module, identify the results proved in prose, and agree on their 22 mathematical expressions. [English](../05_formalization/companion-en.md) · [Español](../05_formalization/companion-es.md) |
| Mathematical examples | PASS | All 1,100 labelled simple graphs through order five were classified. Additional checks cover 289 rational points of the path section, 3,306 signed forests, and 12 partial Hadamard examples. Saturated matching-block witnesses were checked while enumerating 6,569 odd vertex subsets. [Exact transcript](examples.txt) · [Script](../03_reproducibility/check_examples.py) |
| Four print editions and twelve reading files | PASS | The page counts are recorded in the print audit. Both manuscripts print the same 18 numbered equations and the captioned path figure. The source check covers subscripts, set braces, and row endings in the matrices and exponent classification. [PDF inspection](document-checks.json) |
| References, figure, and cross-links | PASS | Both manuscripts cite all ten references. The figure is included in both raster and vector form. The manuscript and companion PDFs point to the corresponding PDFs in the extracted package. [Literature notes](related-work.md) |
| Digital integrity | PASS | The [manifest](../04_integrity/manifest_sha256.txt) covers all other files of the edition. The archive has a separate SHA-256 checksum. [Freeze](../04_integrity/FREEZE.md) |

The English draft underwent the mathematical and editorial review credited in the article. The Lean result above comes from the recorded build of the frozen sources. The present audit checked those source bytes and the printed dependencies against the recorded run. The [companion](../05_formalization/companion-en.md) gives the formal scope of Sections 3.2 and 6.

La revisión de esta edición cotejó las fuentes Lean y los axiomas con la compilación certificada. En el manuscrito se demuestran la existencia de un emparejamiento que cubre todos los vértices salvo uno en el bloque impar saturado, la comparación de rango mínimo, el caso de igualdad del presupuesto adaptativo y sus ejemplos. El [companion](../05_formalization/companion-es.md) identifica por separado el resultado formal correspondiente a cada sección.

**Publication metadata / Metadatos de publicación** — PASS. The identifier supplied by the author is [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172). It is recorded in all four title pages, the citation file, the README, and the series index.

**Reproducible typesetting / Reproducibilidad tipográfica** — PASS. Two builds in separate temporary directories produced byte-identical PDFs for each of the four works. The final build tool versions are recorded in [typesetting-toolchain.txt](typesetting-toolchain.txt). The per-PDF digests are in the [print audit](document-checks.json).

**Final author-review corrections** — PASS for the mathematical and editorial scope: the audit link is package-local and points to the transcript identifying the certified Lean commit, Theorem 5.3 is stated in its formal local form, the nonlinear map is distinguished from the Lovász–Schrijver lifting, and the minimum-rank observation has a direct proof. The DOI is author-supplied; access to the private Zenodo reservation is not available from this session. The bibliographic priority comparison remains preliminary, not a claim of exhaustive novelty.
