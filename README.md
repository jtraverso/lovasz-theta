# Lovász's bound on the Shannon capacity in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

## Positive semidefinite completion and graph optimization · Serie de preprints

**Paper I. Robust positive semidefinite completion: compatible reserves and attained duality in Lean** · Preprint 1.0.1 · [DOI](https://doi.org/10.5281/zenodo.24973117) · [alphaXiv](https://www.alphaxiv.org/abs/2612.robust-psd-completion-duality-lean)

| Work / Obra | English | Español |
|---|---|---|
| Mathematical manuscript / Manuscrito | [PDF](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/paper-i-en.pdf) | [PDF](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/paper-i-es.pdf) |
| Formal companion / Complemento formal | [PDF](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/companion-en.pdf) | [PDF](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/companion-es.pdf) |

[Complete edition / Edición completa](https://github.com/jtraverso/lovasz-theta/releases/download/paper-i-v1.0.1/psd-completion-paper-i-v1.0.1.zip) · [Release and checksums](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-i-v1.0.1) · [TeX, Markdown, source, audits, and series index](https://github.com/jtraverso/lovasz-theta/tree/paper-i-v1.0.1/preprints/THETA-SDP).

**Paper II. Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization** · Preprint 1.0 · [DOI](https://doi.org/10.5281/zenodo.24988172) · [alphaXiv](https://www.alphaxiv.org/abs/2612.sparse-psd-cones-matching-polytopes)

| Work / Obra | English | Español |
|---|---|---|
| Mathematical manuscript / Manuscrito | [PDF](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-en.pdf) | [PDF](preprints/PSD-EDMONDS-II/01_manuscript/paper-ii-es.pdf) |
| Formal companion / Complemento formal | [PDF](preprints/PSD-EDMONDS-II/05_formalization/companion-en.pdf) | [PDF](preprints/PSD-EDMONDS-II/05_formalization/companion-es.pdf) |

[Complete edition / Edición completa](preprints/PSD-EDMONDS-II/) · [Release and checksums](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-ii-v1.0) · [Audit / Auditoría](preprints/PSD-EDMONDS-II/02_validation/AUDIT.md) · [Frozen Lean sources / Fuentes congeladas](preprints/PSD-EDMONDS-II/05_formalization/psd-edmonds-lean-94dd85a.zip).

**Paper III. Powered images of sparse positive semidefinite cones: convexity, block decompositions, and computational complexity** · Preprint 1.0 · DOI: 10.5281/zenodo.24989840

| Work / Obra | English | Español |
|---|---|---|
| Mathematical manuscript / Manuscrito | [PDF](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-en.pdf) | [PDF](preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-es.pdf) |
| Formal companion / Complemento formal | [PDF](preprints/PSD-QUADRATIC-III/05_formalization/companion-en.pdf) | [PDF](preprints/PSD-QUADRATIC-III/05_formalization/companion-es.pdf) |

[Complete edition / Edición completa](preprints/PSD-QUADRATIC-III/) · [Release and checksums](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0) · [Audit / Auditoría](preprints/PSD-QUADRATIC-III/02_validation/AUDIT.md) · [Lean sources / Fuentes Lean](preprints/PSD-QUADRATIC-III/05_formalization/lean/).

**Paper IV. Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws** · Preprint 1.0 · Reserved DOI / DOI reservado: 10.5281/zenodo.25058093

| Work / Obra | English | Español |
|---|---|---|
| Mathematical manuscript / Manuscrito | [PDF](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0-en.pdf) | [PDF](preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0-es.pdf) |
| Formal companion / Complemento formal | [PDF](preprints/PSD-QUADRATIC-IV/05_formalization/companion-en.pdf) | [PDF](preprints/PSD-QUADRATIC-IV/05_formalization/companion-es.pdf) |

[Complete edition / Edición completa](preprints/PSD-QUADRATIC-IV/) · [Release and checksums](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iv-v1.0) · [Audit / Auditoría](preprints/PSD-QUADRATIC-IV/02_validation/AUDIT.md) · [Lean sources / Fuentes Lean](preprints/PSD-QUADRATIC-IV/05_formalization/source/lean/).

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
