# Positive semidefinite completion and graph optimization · Paper III

**Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity**  
**Imágenes por potencias de conos semidefinidos positivos dispersos: convexidad, descomposición en bloques y complejidad computacional**

Juan Pablo Traverso Gianini · Preprint 1.0 · 2026-12-08  
DOI: 10.5281/zenodo.24989840 · [Release / Edición](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0) · [Series repository / Repositorio de la serie](https://github.com/jtraverso/lovasz-theta) · [ORCID](https://orcid.org/0009-0003-6068-4096)

Taking powers of the entries of sparse correlation matrices leads to different convexity classes at exponents one and two. The paper characterizes these transitions, decomposes the convex hull at cut vertices, and gives an exact rational algorithm on graphs with triangle-free or triangular blocks. For general graphs it gives a constant-gap hardness theorem.

Las potencias de las entradas de una matriz de correlación dispersa dan distintas clases de convexidad en los exponentes uno y dos. El artículo caracteriza esas transiciones, descompone la envolvente convexa en los vértices de corte y da un algoritmo racional exacto cuando cada bloque es libre de triángulos o es un triángulo. En grafos generales obtiene una brecha constante de dureza de aproximación.

## Downloads / Descargas

| Work / Obra | English | Español |
|---|---|---|
| Manuscript / Manuscrito | [PDF](01_manuscript/paper-iii-en.pdf) · [TeX](01_manuscript/paper-iii-en.tex) · [Markdown](01_manuscript/paper-iii-en.md) | [PDF](01_manuscript/paper-iii-es.pdf) · [TeX](01_manuscript/paper-iii-es.tex) · [Markdown](01_manuscript/paper-iii-es.md) |
| Formal companion / Complemento de formalización | [PDF](05_formalization/companion-en.pdf) · [TeX](05_formalization/companion-en.tex) · [Markdown](05_formalization/companion-en.md) | [PDF](05_formalization/companion-es.pdf) · [TeX](05_formalization/companion-es.tex) · [Markdown](05_formalization/companion-es.md) |

[Audit / Auditoría](02_validation/AUDIT.md) · [Freeze](04_integrity/FREEZE.md) · [Lean source / Fuente Lean](05_formalization/lean/PaperIII/TriangleScalar.lean) · [Axiom output / Salida axiomática](04_integrity/axiom-audit-9.txt) · [Manifest / Manifiesto](04_integrity/manifest_sha256.txt)

## Main results / Resultados principales

| Section | English | Español |
|---|---|---|
| §§2–4 | Complete clique comparison for the affine elliptope model. Four convexity regimes. A polyhedral hull is the matching polytope. | Comparación completa con el modelo afín del eliptopo en cliques. Cuatro regímenes de convexidad. Toda envolvente poliédrica es el politopo de emparejamientos. |
| §§5–6 | Cut-vertex decomposition and a linear-size formulation on cactus graphs. | Descomposición en vértices de corte y formulación de tamaño lineal en cactus. |
| §7 | Exact polynomial-time optimization on the block class. NP-hardness at relative gap $1/585$ on unrestricted graphs. Exponential linear extension complexity in the number of vertices on a triangle-free family. | Optimización polinomial exacta en la clase de bloques. Dureza NP con brecha relativa $1/585$ en grafos generales. Complejidad de extensión lineal exponencial en el número de vértices para una familia libre de triángulos. |
| §8 | Local characterization of reserved diagonals. | Caracterización local de las diagonales reservadas. |

## Verification and reproduction / Verificación y reproducción

The companion maps eleven Lean theorems to the triangle oracle and the prism loss estimate. The audit records the kernel and lean4lean replays, eleven CERTO certificates, exact examples, and the bilingual document checks. El registro de auditoría distingue las pruebas en el manuscrito, la formalización escalar y los certificados computacionales.

```sh
python3 03_reproducibility/verify_release.py
```

The two figure scripts, the document builder, and the exact tests are under [03_reproducibility](03_reproducibility/). Las versiones del compilador y las dependencias se indican en el [registro formal](04_integrity/formal-freeze.json). The [Git bundle](04_integrity/companion-source.bundle) pins the companion on the history of the series. Both manuscripts also link directly to the companion in this edition.

## Series / Serie

I. **Robust positive semidefinite completion: compatible reserves and attained duality in Lean**, Preprint 1.0.1. [DOI](https://doi.org/10.5281/zenodo.24973117) · [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean)  
II. **Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization**, Preprint 1.0. [DOI](https://doi.org/10.5281/zenodo.24988172) · [alphaXiv](https://www.alphaxiv.org/abs/2612.sparse-psd-cones-matching-polytopes)  
III. **Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity**, Preprint 1.0. DOI: 10.5281/zenodo.24989840 · [Release / Edición](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)

[Citation / Cita](CITATION.cff) · [Licenses / Licencias](LICENSE.md) · [Attribution / Atribución](NOTICE.md)
