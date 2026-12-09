# Formal companion to Paper III: scalar certificates for the triangle and the two prisms

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Paper III · Preprint 1.0 · December 8, 2026**  
**DOI:** 10.5281/zenodo.24989840 · [GitHub release](https://github.com/jtraverso/lovasz-theta/releases/tag/paper-iii-v1.0)  
**Repository:** [https://github.com/jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta)

## 1. Scope of the formalization

The module `PaperIII.TriangleScalar` contains nine theorems over the real numbers. They establish the polynomial identity for the affine triangle in §2, the maximum of the scalar quadratic in §7.1, and the objective and determinant identities for its reconstructed Gram matrix. The two theorems in `PaperIII.PrismThreshold` give the scalar loss bound in Appendix A. The step from a Gram matrix to a graph realization, the classification of images, the optimization algorithm, and the complexity theorems are proved in the [manuscript](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/01_manuscript/paper-iii-en.pdf). Paper II supplies the earlier formal development of the matching identity.

After fixing $t=R_{23}$, the change of variable $s^2=a^2+b^2+2abt$ reduces maximization to the score $s+qs^2$ plus a constant, where $q=c/(2ab)$ when $ab\ne0$. Its interval has endpoints $|a-b|$ and $|a+b|$, taken in increasing order. For $q\ge0$ the score increases on this interval. For $q<0$ the nearest interval point to $-1/(2q)$ maximizes the score. Writing this point as $\min(u,\max(l,-1/(2q)))$ treats both boundary cases and the interior stationary point in one expression.

## 2. Declarations and axiom output

Lean reports exactly `propext`, `Classical.choice`, and `Quot.sound` for each of the eleven declarations in the namespace `PSDPowered`. The compiler transcripts cover the [triangle](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/axiom-audit-9.txt) and the [prisms](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/axiom-audit-2.txt).

| Declaration | Mathematical content |
|---|---|
| `bestS_mem` | The selected point belongs to the interval. |
| `score_mono_nonneg` | The score is increasing in the weak sense on the nonnegative axis when $q\ge0$. |
| `score_center_diff` | The score difference at a stationary point is $q(s-t)^2$. |
| `clamp_sq_dist` | Projection onto the interval minimizes the squared distance to the center. |
| `bestS_max` | The selected point maximizes the score on a nonnegative interval. |
| `stationary_value` | Substitution gives the value in (7.3) when $abc\ne0$. |
| `affine_triangle_det` | Expansion gives the determinant in (2.5). |
| `reconstructed_objective` | For $s\ne0$, (7.4) attains $s+ct$. |
| `reconstructed_det_zero` | For $s\ne0$, the reconstructed order-three determinant vanishes. |
| `prism_weighted_bound` | The quadratic form in Appendix A is at most $8126/945$ times the total loss. |
| `prism_threshold` | At total loss at most $5/43$, the scalar angle comparison is strict. |

The order arguments use `linarith` and `nlinarith` after the relevant nonnegative products have been supplied. The polynomial identities use `ring`. The reconstruction first clears a nonzero denominator with `field_simp`. The planar Gram construction in the manuscript also checks the order-two minors through its explicit unit vectors.

## 3. Source and reproduction

The frozen project uses Lean 4.35.0-rc3 and mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`. The [five-file manifest](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/FROZEN-LEAN-SHA256.txt) identifies the [triangle module](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/05_formalization/lean/PaperIII/TriangleScalar.lean), the [prism module](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/05_formalization/lean/PaperIII/PrismThreshold.lean), and their common build configuration. The complete source revision is `93d1d95605082016ca1b760bdb6ece9fcac1351c`. Run these commands from the Lean project directory.

```sh
lake exe cache get
lake build PaperIII.TriangleScalar PaperIII.PrismThreshold
lake env lean -DwarningAsError=true PaperIII/TriangleScalar.lean
lake env lean -DwarningAsError=true PaperIII/PrismThreshold.lean
```

Both modules compiled with warnings treated as errors. The kernel replayed each from an empty environment. The independent checker `lean4lean` accepted each export, including its dependencies, with 6,717 declarations for the triangle and 6,450 for the prisms. The [verification record](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/04_integrity/formal-freeze.json) identifies the sources and evidence.

## 4. Independent algebraic checks

CERTO verifies three polynomial identities by expanding explicit cofactors. They cover the determinant of the reconstructed Gram matrix, the reconstructed objective, and the exact loss for weights $(1,1,-1)$. For those weights the best full triangle state is $5/4$, and after optimization over the first vector its loss from $5/4$ is exactly $(s-1)^2/4$.

A fourth specification checks the endpoint condition on a general interval. For $q\ge0$ and $l<u$, the upper endpoint maximizes the score exactly when $1+q(l+u)\ge0$. Indeed, the difference between its value at $u$ and at $s$ is $(u-s)(1+q(u+s))$. The second factor is smallest at $s=l$, which also proves necessity by comparison with the lower endpoint. A point interval is immediate. The hypothesis $l\ge0$ used in the triangle application suffices here. CERTO replayed both a certificate of the inequality and an audit with a rational counterexample for each of the four assumptions removed in turn. The [specifications and replay records](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/03_reproducibility/certo/README.md) give the exact scope of all five certificates.

Six CERTO specifications check the inequalities used for one prism, the angle estimate after two prisms, and the passage from monochromatic edges to relative loss. One gives an exact rational counting certificate for $1/585$. The symbolic six-vector check verifies the kernel relations and the span of the outer products in Proposition 2.4. The geometric and graph arguments appear in the manuscript. [Specifications and evidence](https://github.com/jtraverso/lovasz-theta/blob/paper-iii-v1.0/preprints/PSD-QUADRATIC-III/03_reproducibility/certo-prisms/README.md)
