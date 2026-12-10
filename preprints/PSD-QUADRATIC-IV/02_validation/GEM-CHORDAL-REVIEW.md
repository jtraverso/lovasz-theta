# Paper IV: gem obstruction and chordal boundary

**Decision: PASS for the mathematical arguments reviewed below.**  
**Review date: December 10, 2026.**  
**Baseline: Preprint 1.0, commit `f0902fa31f29138f1a987f6a084b5801ded8ec7d`.**

This report covers every step of Appendix A, including Corollary A.2, and the structural and obstruction arguments in Theorem 3.5. It checks the degenerate cases, attainment, polynomial arithmetic and exact output claim. No mathematical correction is required. The source and its formal freeze were not changed.

The script `03_reproducibility/verify_gem_chordal.py` was executed against the baseline manuscript restored from the verified review archive and then rerun against the final manuscript. The audited section hashes agree exactly. Its fresh `GEM-CHORDAL-EXACT.json` records **32 successful exact checks**: Schur-complement entries, norms and nonedges of the attaining configuration, the apex eigenvector, polynomial identities, rational endpoint values, exact root counts in the stated intervals and the planar K4 witness. These calculations support the written review; they are not a Lean build or a formalization of the graph classification.

## 1. The gem: every feasible Gram representation is covered

### Gram reduction and sign changes

The gem has path 1–2–3–4, an apex adjacent to all four path vertices, and exactly the nonedges 13, 14 and 24. Successive sign changes along the path make its three correlations nonnegative. They preserve the projectors, all squared objective coordinates and all prescribed zeros; zero correlations cause no exception.

In the order `(u1,u4,u2,u3)`, the path Gram matrix is

$$
\begin{pmatrix}
1&0&x&0\\
0&1&0&z\\
x&0&1&y\\
0&z&y&1
\end{pmatrix}.
$$

The first principal block is the identity, so its Schur complement gives exactly `delta1=1-x²`, `delta2=1-z²`, and `y²<=delta1 delta2`. This uses no nonsingularity assumption on the full Gram matrix. The path objective is exactly `2-delta1-delta2-y²`.

### Apex optimization and the case lambda=0

The apex objective is the Rayleigh quotient of `T=P2+P3-P1-P4`. The ambient dimension is unrestricted: a positive top eigenvalue is attained in its eigendirection, and an additional orthogonal unit vector permits value zero. Thus (A.3), with `lambda=max(0,lambda_max(T))`, is exact. The operator inequality `T<=P2+P3<=2I` gives `0<=lambda<=2`.

When lambda is zero the objective is at most two. The later zero-parameter construction attains two. All subsequent inversions and divisions occur only in the positive-lambda case, so no singular boundary is discarded.

### The spectral constraint and its singularity

The columns of `U=[u1,u4]` are orthonormal. Consequently `UU^T` is a projection and the displayed formula for `(lambda I+UU^T)^(-1)` is valid. The two Schur complements applied to the augmented matrix yield the stated equivalence with `W^T(lambda I+UU^T)^(-1)W<=I`, where `W=[u2,u3]`.

The substitutions are

$$
W^TW=\begin{pmatrix}1&y\\y&1\end{pmatrix},
\qquad W^TUU^TW=\operatorname{diag}(x^2,z^2).
$$

Multiplying by `lambda(lambda+1)>0` produces exactly the two diagonal entries `lambda²-delta_i` and the off-diagonal entries `-(lambda+1)y` of M(lambda). All four entries were checked symbolically.

At an actual positive top eigenvalue, singularity is proved rather than imposed. If `T xi=lambda xi` and `W^T xi=0`, then `lambda||xi||²=-||U^T xi||²`, a contradiction. The nonzero vector `W^T xi` therefore belongs to the kernel of the smaller Schur complement. This proves both positive semidefiniteness and the determinant equality in (A.4) for an arbitrary feasible realization.

### The upper bound is uniform, without a symmetry restriction

Expansion of (A.4), together with `delta1 delta2>=y²`, gives (A.5). The nonnegative factors `lambda²-delta_i` have product `y²(lambda+1)²`, so their arithmetic–geometric mean gives

$$
2\lambda^2-(\delta_1+\delta_2)\ge2(\lambda+1)y.
$$

The independent bound `delta1+delta2>=2y` then yields (A.6). Their substitution in the objective proves (A.7). Every multiplier has the required sign. In particular, the argument never divides by y or by either defect, and covers their zero values.

Thus the argument bounds the entire graph optimization. The equal-defect configuration is introduced only to prove attainment.

## 2. The gem: attainment and arithmetic obstruction

### Every point of the scalar maximization interval is attained

For `0<lambda<=2`, the choice `y=lambda²/(lambda+2)` lies in `(0,1]`; explicitly,

$$
1-y=\frac{(2-\lambda)(\lambda+1)}{\lambda+2}\ge0.
$$

The four path vectors in (A.8) are unit and satisfy all three prescribed nonedge orthogonalities. They have `delta1=delta2=y`, making the scalar bounds equalities.

The indicated 2-by-2 restriction of T has characteristic polynomial `t²-yt-2y`. Its positive eigenvalue is lambda. Its second eigenvalue is

$$
y-\lambda=-\frac{2\lambda}{\lambda+2}<0,
$$

and the perpendicular direction has eigenvalue `-y`. Hence lambda is the largest eigenvalue of the full operator, not merely an eigenvalue of a compression.

The displayed apex before normalization has coordinates `sqrt(y(1-y)), sqrt(y(1-y)), lambda+y`. It is nonzero because `lambda+y>0`. Its eigenvector equation was checked by exact reduction using `a²=1-y`, `b²=y` and `lambda²=y(lambda+2)`. This includes `lambda=2,y=1`, where the apex is along e3. At lambda zero, the separate configuration in the manuscript is feasible and has value two. Consequently (A.9) is an exact equality of the graph optimum with the scalar maximum over `[0,2]`.

### Unique maximizing root and value bounds

The derivative identity `H'=-P/(lambda+2)^3` is exact. On the nonnegative half-line, every term of P' is nonnegative and its constant term is four, so P is strictly increasing. Its values at zero and two have opposite signs. The root is positive, is unique and is the unique maximizer of H on the interval.

The printed values at `13/20` and `2/3` are exact. The checker independently counts one positive root and one root in that rational bracket by exact polynomial root counting. The monotonicity and endpoint proof in the manuscript is itself sufficient.

Expansion confirms the complete elimination identity (A.10), including J and the numerator representation of H. Its denominator does not vanish at the positive root. It therefore implies Q(H(lambda))=0.

The lower bound for the graph optimum in (A.11) validly uses the attainable value `H(2/3)=83/36`. The upper bound follows from its displayed gap identity: the numerator is positive at zero and, for positive lambda, its term `2lambda^4` is strictly positive while every other term is nonnegative.

The rational-root argument is correct. A reduced rational root of Q has denominator dividing four and is thus an integer multiple of one quarter. None lies strictly between `9/4` and `10/4`. Irrationality does not depend on an irreducibility or minimal-polynomial assertion.

### Corollary A.2 needs no maximality premise

The lower-gap identity and its rational margin `559/405` in (A.12) were checked exactly. On the root bracket, the negative powers are bounded using `lambda<2/3`, while the positive linear term uses `lambda>13/20`. The resulting strict lower bound applies to the whole bracket and does not compare H with a maximum or an attaining graph configuration.

The corollary therefore derives its interval, value bounds and irrationality directly from `lambda>=0` and `P(lambda)=0`. This is the statement implemented by the current `GemPositiveRoot` module; the witness-dominance hypothesis in an older historical endpoint is unnecessary here.

## 3. The chordal boundary in Theorem 3.5

### The 2-tree reduction

Bridges are books B0. In a two-connected chordal block with at least three vertices, the standard simplicial-vertex property supplies a vertex v. Two-connectivity forces degree at least two. Its neighbors form a clique, and exclusion of K4 forces degree at most two. Thus its two neighbors a,b are adjacent.

Deleting v preserves two-connectivity. The remainder is connected because the original graph is two-connected. If z were a cut vertex of the remainder, the remaining neighbors of v would lie in one component: a,b are adjacent if both remain, and otherwise there is at most one. Adding v back could not join different components. This would contradict two-connectivity of the original graph. The induction starts at the triangle and reverses exactly into insertions of a vertex on an existing edge, proving the 2-tree assertion.

### The first nonbook insertion

The first four vertices of a 2-tree form a diamond, with a central edge ab and two leaves. Insertions on ab keep the graph a book. At the first different insertion, the current graph is still a book with at least two leaves. Interchanging the hubs if necessary makes the insertion edge au, where u is a leaf. Let z be the new vertex and v another old leaf.

The seven listed edges on `{a,b,u,v,z}` are exactly those present. Vertex a is universal and the remaining vertices induce `v-b-u-z`. Later insertions add no edges between existing vertices, so the gem persists as an induced subgraph.

A book contains no K4. Any five-vertex induced subgraph containing both hubs has two universal vertices and hence is not a gem; with at most one hub it is a star or an independent set. Smaller books cannot contain a gem. Blocks inherit chordality and are induced. Both obstructions are two-connected and therefore lie within a single block when present. These facts prove conditions 3 and 4 equivalent, including the manuscript's bridge and isolated-vertex conventions.

### Transfer of the irrational obstructions and remaining implications

For an induced F, restriction of a feasible matrix gives one inequality for the zero-extended objective. Direct sum of a realization on F with identity coordinates outside gives the reverse inequality. The two optima are therefore equal, even though zero-weight edges outside F remain allowed support edges.

For K4, fixing u1,u3 leaves the choices of u2 and u4 independent. The relevant top eigenvalues are `1+t` and `sqrt(1-t²)`. Their sum is at most `1+sqrt(2)`, with equality at `t=1/sqrt(2)`. The printed four angles attain it; their objective was checked exactly. The allowed zero-weight edges 13 and 24 are correctly retained.

Appendix A supplies the global gem value. Extending either obstruction by zero weights gives weights in `{-1,0,1}` on G and contradicts universal rationality. The positive implication uses Theorem 3.4 for book blocks and yields precisely a rational squared-coordinate optimizer; a rational Gram realization is not asserted. A rational objective evaluated at that vector is rational. Every implication in Theorem 3.5 therefore closes. This particular report does not claim a fresh review of every internal step of the earlier book oracle.

## 4. Scope and disposition

The polynomial and scalar endpoints were compared with the current `GemAlgebra`, `GemPolynomial` and `GemPositiveRoot` sources. Their scope agrees with the manuscript. The spectral reduction, attaining Gram argument and all-order chordal classification remain written proofs. No new Lean build was performed by this audit and no additional graph-level formalization is claimed.

The publisher's [original Howorka record](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.3190050314) confirms the 1981 bibliographic data: *Journal of Graph Theory* 5(3), 323–331, DOI `10.1002/jgt.3190050314`. The ptolemaic terminology is contextual and is not needed by the supplied proof. This report does not claim to have reviewed the full external article.

**CERT:** the complete written gem obstruction and scalar corollary, the structural chordal classification, transfer of optima and the explicit obstruction constructions pass. All 32 exact checks pass.

**OPEN formalization, already disclosed:** the graph/spectral adapter and the all-order chordal classification. These are not gaps in the written proof.

**Required corrections in these sections:** none.

Reproduction:

```sh
python3 03_reproducibility/verify_gem_chordal.py \
  --manuscript /path/to/paper-iv-preprint-1.0-en.md \
  --output GEM-CHORDAL-EXACT.json
```

The result records the full manuscript hash and separate hashes for §3.5 and Appendix A. Those two section hashes agree with the audited baseline and allow this review to accompany later front-matter and editorial changes without claiming that an altered proof was inspected.
