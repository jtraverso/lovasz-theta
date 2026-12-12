# Positive semidefinite completion and graph optimization

> **Paper IV 1.0.1 — formal closure verified.** [Audit](preprints/PSD-QUADRATIC-IV/02_validation/AUDIT.md) · [Public manuscript API](preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md) · [Edition history](preprints/PAPER-IV-FORMAL-STATUS.md).
>
> **Paper IV 1.0.1 — cierre formal verificado.** [Auditoría](preprints/PSD-QUADRATIC-IV/02_validation/AUDIT.md) · [API pública del manuscrito](preprints/PSD-QUADRATIC-IV/05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md) · [Historial de versiones](preprints/PAPER-IV-FORMAL-STATUS.md).

Author and maintainer: **Juan Pablo Traverso Gianini**.

This repository contains the four-paper series on positive semidefinite completion and graph optimization, together with the original Lean formalization of Lovász's bound on Shannon capacity.

Este repositorio reúne los cuatro artículos de la serie sobre completación semidefinida positiva y optimización en grafos, junto con la formalización original en Lean de la cota de Lovász para la capacidad de Shannon.

## Papers I–IV / Artículos I–IV

All four editions are under `preprints/` and use the same five-part package layout. The [series index](preprints/README.md) provides manuscripts, bilingual formal companions, audits, identifiers, and release links for every paper.

Las cuatro ediciones están en `preprints/` y comparten la misma estructura de cinco carpetas. El [índice de la serie](preprints/README.md) reúne manuscritos, companions bilingües, auditorías, identificadores y releases.

| Paper | Title / Título | Version | English | Español |
|---|---|---|---|---|
| I | [Robust positive semidefinite completion: compatible reserves and attained duality in Lean](preprints/THETA-SDP/) | 1.0.1 | [PDF](preprints/THETA-SDP/01_manuscript/paper-i-en.pdf) · [MD](preprints/THETA-SDP/01_manuscript/paper-i-en.md) | [PDF](preprints/THETA-SDP/01_manuscript/paper-i-es.pdf) · [MD](preprints/THETA-SDP/01_manuscript/paper-i-es.md) |
| II | [Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization](preprints/PSD-EDMONDS-II/) | 1.0 | [PDF](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-en.pdf) · [MD](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-en.md) | [PDF](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-es.pdf) · [MD](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-es.md) |
| III | [Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity](preprints/PSD-QUADRATIC-III/) | 1.0 | [PDF](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-en.pdf) · [MD](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-en.md) | [PDF](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-es.pdf) · [MD](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-es.md) |
| IV | [Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws](preprints/PSD-QUADRATIC-IV/) | 1.0.1 | [PDF](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-en.pdf) · [MD](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-en.md) | [PDF](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-es.pdf) · [MD](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0.1-es.md) |

[Series index / Índice de la serie](preprints/README.md) · [Complete editions and checksums / Ediciones completas y hashes](distributions/README.md) · [Machine-readable catalogue / Catálogo estructurado](preprints/catalog.json)

## Repository layout / Estructura del repositorio

| Location | Contents / Contenido |
|---|---|
| `preprints/` | Papers I–IV: manuscripts, validation, reproduction, integrity, and formal companions. / Artículos I–IV con manuscritos, validación, reproducción, integridad y companions formales. |
| `distributions/` | Download index for all four complete editions and release archives used by the publication workflows. / Índice de descarga de las cuatro ediciones y archivos usados por los flujos de publicación. |
| `ThetaLib/`, `Challenge.lean`, `Solution.lean` | Original Lovász–Shannon formalization, described below. / Formalización original de Lovász–Shannon, descrita más abajo. |
| `.github/` | Repository verification and publication workflows. / Flujos de verificación y publicación. |

Each paper's `05_formalization/` directory contains its formal companion and frozen-source documentation. Use that edition's `03_reproducibility/` instructions and pinned toolchain to reproduce it. The build instructions below apply to the original Lovász–Shannon project at the repository root.

Cada artículo conserva su companion y la documentación de sus fuentes congeladas en `05_formalization/`. Para reproducir una edición, consulta su carpeta `03_reproducibility/` y la versión de herramientas allí indicada. Las instrucciones de compilación de esta portada corresponden al proyecto Lovász–Shannon de la raíz.

The root [Apache-2.0 license](LICENSE) covers the original formalization. Each preprint package includes its own licensing and attribution files.

## The Lovász–Shannon formalization / Formalización de Lovász–Shannon

The *strong power* `G^⊠k` (`ShannonCapacity.strongPow G k`) has vertex set `Fin k → V`, two
distinct tuples being adjacent when every coordinate is equal or adjacent in `G`. An *orthonormal
representation* of `G` in `ℝ^d` (`ShannonCapacity.IsOrthonormalRep`) assigns unit vectors to the
vertices so that distinct non-adjacent vertices get orthogonal vectors. The *Shannon capacity* is
`Θ(G) = sup_{k ≥ 1} α(G^⊠k)^{1/k}` (`ShannonCapacity.shannonCapacity`), with `α` Mathlib's
`SimpleGraph.indepNum`. All statements are in the namespace `ShannonCapacity`:

1. `indepNum_le`, **Lovász (1979)**. If `u` is an orthonormal representation, `c` a unit vector
   and `1 ≤ t (c · uᵢ)²` for every vertex (with `t ≥ 0`), then `α(G) ≤ t`.
2. `indepNum_strongPow_le`, **multiplicativity**. Under the same hypotheses `α(G^⊠k) ≤ t^k`.
3. `indepNum_strongPow_cycle_five`. For the 5-cycle, `α(C₅^⊠k)² ≤ 5^k` for every `k`.
4. `indepNum_strongPow_cycle_five_two`, **Shannon (1956)**. `α(C₅^⊠2) = 5`.
5. `shannonCapacity_cycle_five`, **Lovász (1979)**. The Shannon capacity of the pentagon is `√5`.

The definitions are stated in `Challenge.lean`; `comparator.json` selects only the theorems, and
the definitions enter the check only as part of the theorem statements that use them. Mathlib has
independence numbers and the cycle graphs, but neither strong products nor the Shannon capacity.

## Files

- [`Challenge.lean`](Challenge.lean): the definitions and the audited statements. It imports only
  Mathlib.
- [`Solution.lean`](Solution.lean) and [`ThetaLib/`](ThetaLib): the proofs.
- [`comparator.json`](comparator.json): the theorems that are compared.
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proofs go

* **The bound.** The vectors of a maximum independent set are orthonormal, so by Bessel's
  inequality (proved directly from `0 ≤ ‖c − Σ (c·uᵢ) uᵢ‖²`) the squares `(c·uᵢ)²` sum to at most
  `‖c‖² = 1`; each is at least `1/t`.
* **Multiplicativity.** The tensor products of the vectors, indexed by `Fin k → Fin d`, form an
  orthonormal representation of the strong power with handle `c^{⊗k}`, because the dot product of
  tensors is the product of the coordinate dot products and two distinct non-adjacent tuples
  differ in a coordinate where they are distinct and non-adjacent.
* **The pentagon.** Lovász's umbrella `uᵢ = (s cos(2πi/5), s sin(2πi/5), h)` with `h² = 1/√5`,
  `s² = 1 − 1/√5` and handle `(0, 0, 1)` is an orthonormal representation of `C₅` (orthogonality
  uses `cos(4π/5) = −(1 + √5)/4`), with `t = √5`. Shannon's independent set `{(i, 2i)}` of
  `C₅ ⊠ C₅` gives `α(C₅^⊠2) ≥ 5`, so every term of the supremum is at most `√5` and the term
  `k = 2` equals `√5`.

## Sources

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979) 1–7,
  doi:10.1109/TIT.1979.1055985.
* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2 (1956)
  8–19, doi:10.1109/TIT.1956.1056798.

## Authorship and use of AI

The author chose the result. The statements and proof plan were written with Claude in Claude
Code (the umbrella's orthogonality was first checked numerically). Harmonic's Aristotle produced
the proofs, which were audited and rebuilt locally. Lean checks everything mechanically. See
`formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
