# Positive semidefinite completion and graph optimization · Paper I

**Robust positive semidefinite completion: compatible reserves and attained duality in Lean**  
**Completación semidefinida positiva robusta: reservas compatibles y dualidad con óptimo alcanzado en Lean**

Juan Pablo Traverso Gianini · Preprint 1.0.1 · 2026-12-08  
[DOI 10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117) · [GitHub release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-i-v1.0.1) · [Author / Autor](https://orcid.org/0009-0003-6068-4096)

How much trace suffices to complete every request in a graph's edge box? Paper I compares a diagonal that can adapt to the request with a single diagonal reserved in advance. The budgets agree on chordal graphs and cycles. On complete bipartite graphs they can differ, and their equality is related to partial Hadamard matrices.

¿Cuánta traza se necesita para completar toda solicitud en la caja de aristas de un grafo? El artículo compara una diagonal que puede adaptarse a cada solicitud con una única diagonal reservada de antemano. Los presupuestos coinciden en grafos cordales y ciclos. En grafos bipartitos completos pueden diferir, y su igualdad se relaciona con las matrices de Hadamard parciales.

## Downloads / Descargas

| Work / Obra | English | Español |
|---|---|---|
| Mathematical manuscript / Manuscrito | [PDF](01_manuscript/paper-i-en.pdf) · [TeX](01_manuscript/paper-i-en.tex) · [Markdown](01_manuscript/paper-i-en.md) | [PDF](01_manuscript/paper-i-es.pdf) · [TeX](01_manuscript/paper-i-es.tex) · [Markdown](01_manuscript/paper-i-es.md) |
| Formal companion / Complemento formal | [PDF](05_formalization/companion-en.pdf) · [TeX](05_formalization/companion-en.tex) · [Markdown](05_formalization/companion-en.md) | [PDF](05_formalization/companion-es.pdf) · [TeX](05_formalization/companion-es.tex) · [Markdown](05_formalization/companion-es.md) |

[Complete bilingual edition / Edición bilingüe completa (ZIP)](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip) · [ZIP SHA-256](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip.sha256) · [Audit / Auditoría](02_validation/AUDIT.md)

## Main results / Resultados principales

| Result / Resultado | In the manuscript / En el manuscrito |
|---|---|
| Duality / Dualidad | §2–5. Attainment at a finite supremum and applications to the theta program and Max-Cut. |
| Adaptive and reserved budgets / Presupuestos adaptativo y reservado | Theorems 10.1 and 10.2. A normalized sparse correction for the adaptive problem and a dual test for a common diagonal. |
| Chordal and split graphs / Grafos cordales y split | §11.1. Equality of the two budgets, a reciprocal clique program, and an exact complete-split formula. |
| Bipartite graphs and cycles / Grafos bipartitos y ciclos | §§11.2–11.4. Two-hub separation, a partial Hadamard criterion, and the exact common cycle value. |

## Formal companion and reproduction / Complemento formal y reproducción

The companion maps statements to declarations, identifies hypotheses and scope, and gives build instructions. El complemento relaciona los enunciados con las declaraciones Lean, identifica las hipótesis formalizadas y documenta la reproducción.

[Lean 4.36.0 source](https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051) · [Successful Lean build](https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891) · [153 exact axiom outputs](04_integrity/axiom-audit-153.txt) · [Freeze manifest](04_integrity/FREEZE.md) · [Numerical checks](02_validation) · [Reproduction scripts](03_reproducibility)

Run `python3 03_reproducibility/verify_release.py` in the extracted directory to check the edition against its SHA-256 manifest. Para comprobar la edición extraída, el verificador requiere solo la biblioteca estándar de Python.

## Series / Serie

I. **Robust positive semidefinite completion**. Published bilingual edition 1.0.1.  
II. **Sparse positive semidefinite cones and matching polytopes**. Research manuscript in preparation / manuscrito en preparación.

[Citation / Cita](CITATION.cff) · [Licenses / Licencias](LICENSE.md) · [Attribution / Atribución](NOTICE.md)
