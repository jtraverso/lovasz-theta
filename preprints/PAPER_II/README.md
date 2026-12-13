# Positive semidefinite completion and graph optimization · Paper II

**Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization**  
**Conos semidefinidos positivos dispersos y politopos de emparejamientos: optimización cuadrática exacta**

Juan Pablo Traverso Gianini · Preprint 1.0 · 2026-12-08  
[DOI: 10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172) · [Series repository / Repositorio de la serie](https://github.com/jtraverso/lovasz-theta) · [ORCID](https://orcid.org/0009-0003-6068-4096)

For which graphs does squaring the edge entries of a normalized sparse positive semidefinite matrix generate the matching polytope? After taking the convex hull, equality holds exactly for triangle-free graphs. The squared image itself equals the polytope exactly for disjoint unions of stars. Two scalar polynomial inequalities yield the odd-set constraints and characterize the spectrum of every saturated odd block.

¿Para qué grafos generan el politopo de emparejamientos los cuadrados de las entradas sobre las aristas de una matriz semidefinida positiva dispersa normalizada? Al tomar la envolvente convexa, la igualdad vale exactamente en los grafos libres de triángulos. La propia imagen cuadrática coincide con el politopo exactamente en las uniones disjuntas de estrellas. Dos desigualdades polinómicas escalares dan las restricciones de conjunto impar y caracterizan el espectro de cada bloque impar saturado.

## Downloads / Descargas

| Work / Obra | English | Español |
|---|---|---|
| Manuscript / Manuscrito | [PDF](01_manuscript/paper-ii-en.pdf) · [TeX](01_manuscript/paper-ii-en.tex) · [Markdown](01_manuscript/paper-ii-en.md) | [PDF](01_manuscript/paper-ii-es.pdf) · [TeX](01_manuscript/paper-ii-es.tex) · [Markdown](01_manuscript/paper-ii-es.md) |
| Formal companion / Complemento de formalización | [PDF](05_formalization/companion-en.pdf) · [TeX](05_formalization/companion-en.tex) · [Markdown](05_formalization/companion-en.md) | [PDF](05_formalization/companion-es.pdf) · [TeX](05_formalization/companion-es.tex) · [Markdown](05_formalization/companion-es.md) |

[Audit / Auditoría](02_validation/AUDIT.md) · [Exact axiom output / Transcripción axiomática](04_integrity/axiom-audit-72.txt) · [Frozen Lean sources / Fuentes Lean congeladas](05_formalization/psd-edmonds-lean-94dd85a.zip) · [Edition manifest / Manifiesto de la edición](04_integrity/manifest_sha256.txt)

## Main results / Resultados principales

| Section | English | Español |
|---|---|---|
| §1, §3–4 | The convex hull of the squared edge entries is the matching polytope exactly on triangle-free graphs. | La envolvente de los cuadrados coincide con el politopo de emparejamientos exactamente en los grafos libres de triángulos. |
| §2–3 | A second-moment bound detects inertia. Equality determines the eigenvalues and multiplicities of a saturated odd block. | Una cota para el segundo momento depende de la inercia. La igualdad determina los autovalores y sus multiplicidades en un bloque impar saturado. |
| §5 | Arbitrary real edge weights admit a matching optimizer. The exponent and the need for convexification have exact graph characterizations. | Para pesos reales arbitrarios existe un emparejamiento óptimo. Se caracteriza la igualdad para cada exponente y cuándo hace falta convexificar. |
| §6 | The matching number bounds the adaptive completion budget. Equality is characterized by a feasible correction with constant absolute edge entries. | El número de emparejamiento acota el presupuesto adaptativo. La igualdad equivale a que exista una corrección factible con módulo constante sobre las aristas. |

## Verification and reproduction / Verificación y reproducción

The 72 named Lean declarations were built and audited at commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`. The companion relates each declaration to the manuscript and identifies the results developed in prose. The exact examples cover every labelled simple graph through order five. The audit records the exact axiom dependencies, frozen sources, and bilingual checks.

La auditoría distingue las dependencias axiomáticas de cada declaración. Los comprobantes incluyen las fuentes fijadas, las salidas exactas y controles de correspondencia entre idiomas. [Lean build](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Freeze](04_integrity/FREEZE.md) · [Examples / Ejemplos](02_validation/examples.txt)

From the extracted package / Desde el paquete extraído:

```sh
python3 03_reproducibility/verify_release.py
```

This verifies the complete file inventory, the frozen project, the 72 axiom lists, and the example transcript using the Python standard library.

Las instrucciones para repetir la compilación Lean están en el [índice de fuentes](05_formalization/SOURCE.md).

## Series / Serie

I. **Robust positive semidefinite completion: compatible reserves and attained duality in Lean**, Preprint 1.0.1. [DOI](https://doi.org/10.5281/zenodo.24973117) · [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean)  
II. **Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization**, Preprint 1.0. [DOI](https://doi.org/10.5281/zenodo.24988172)

[Citation / Cita](CITATION.cff) · [Licenses / Licencias](LICENSE.md) · [Attribution / Atribución](NOTICE.md)
