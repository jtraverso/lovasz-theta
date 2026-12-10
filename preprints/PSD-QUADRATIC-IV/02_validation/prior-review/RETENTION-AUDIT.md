# Independent mathematical review: exact pentagon and width-two retention

**Verdict: PASS for the stated mathematical claims.** Reviewed the supplied Appendix D and Section 6.7 against Theorem 5.2, the square curve, and block locality in the manuscript. No numerical experiments or new formalization were used. No logical defect was found in the convexity reduction, degenerate cases, dual tests, or distinction between raw and convexified images.

## D.1: the dual and its test set

The primal cap problem is feasible at zero and bounded. Its dual is obtained by eliminating the nonnegative cap multipliers, giving (D.1); truncating an incidence multiplier to one is valid even for zero marginal data. The objective is affine on each cell of the hyperplane arrangement. A fractional connected component of active equations that is bipartite admits an alternating two-sided perturbation, so cannot occur at a cell vertex. For a bipartite compatibility graph all vertices are binary. For the pentagon, an odd active cycle uses all five coordinates, forcing the single additional all-half point. Subtracting the required value `z(E)-1` gives precisely (D.2) and, at the all-half point, `z(E)<=2`.

These are dual inequalities for one finite primal LP, not separate probabilistic constructions. Once they all hold, one feasible pair-mass vector `q` supplies one matching law through (5.3), and Theorem 5.2 proves all nonnegative Poisson product tests for that same law. Corollary 5.3 also gives its homogeneous bounds.

## D.2: the pentagon

The use of Bessel's adjacent budgets and the quadratic matching-polytope inclusion is justified for the raw supported Gram image. The subset cases exhaust all cardinalities. A consecutive triple has determinant `1-a-b-c+ac>=0`, stronger than its binary test; a nonconsecutive triple has exactly one adjacent pair and a third edge disjoint from both.

For four edges, the two path minors produce the stated containing rectangle. Direct algebra gives all four corner values in (D.4). The last one is nonnegative because `bc<=1/4`. The boundary cases `b=1` and `c=1` are treated correctly: their test values reduce to `d` and `a`, respectively, with no denominator used.

For all five edges, labeling the largest adjacent pair as `b,c` makes the fifth coordinate contribute exactly `e(2s-1)`. The remaining case `s<1/2,m>1` is correctly covered by (D.5): summing compatible-neighbor lower bounds counts each compatible pair twice, and `m(m-1)>=m-1` when `m>1`.

Thus a full quadratic law exists for each raw Gram input. For `r>=2`, its target powered coordinates decrease coordinatewise, and independent thinning preserves the simultaneous product bounds. This proves `kappa_r(C5)=1` for every stated exponent.

The convexified counterexample is correct. The vector `(1/4,3/4,1/4,0,0)` belongs to the matching polytope but would require its sole positive pair mass to be at least `1/4`, above the cap `1/8`. No claim of full retention on the convex hull has been inferred from the raw-image theorem.

## D.3: width two

The proof deliberately establishes a stronger inequality for every two-row array satisfying (D.6). Zeroing entries outside a binary test preserves these budgets. Therefore neither this step nor the subsequent support reductions needs to preserve Gram realizability.

For a fixed first row, deleting negative-coefficient coordinates can only increase the target `T`. The remaining objective is convex for every real `p>=1`, so a maximum occurs at a vertex of the capped simplex. Such a vertex has at most one positive coordinate below its cap. Two capped positive coordinates already sum to at least one, because the other row has sum at most one; hence a third positive coordinate is impossible. Applying the same reasoning to the other row leaves both supports of size at most two and keeps all budgets valid.

The support cases are exhaustive: disjoint supports; union of size at most two; or exactly one shared column and a separate private column in each row. In the square case, the opposite-pair maxima sum to at most one and the dominating alternating vector is a genuine square Gram vector. The square curve and thinning therefore apply. Interchanging the two opposite pairs if desired places its parameter in the half-interval used in Theorem 5.6.

In the remaining three-column case, the rectangle in (D.8) contains the original private marginals. At its three corners with a zero private coordinate, the data still satisfy the square budgets. At the fourth corner, `x+y<=1` ensures one private marginal dominates its shared counterpart; hence `AB>=2ab`. Both row sums stay at most one because `p>=1`, proving (D.9). Separate affinity then proves the full rectangle. This includes zero rows, zero caps, `t=0`, and `p=1`.

The induced-square extension by new orthogonal unit vectors and restriction of a law proves the reverse inequality for every `m>=2`. Thus `kappa_r(K_{2,m})=kappa_r(C4)` with the asserted quantifiers.

## D.4 and Corollary 6.8

A nonbipartite 2-connected triangle-free block with matching number at most two contains an induced pentagon. Any edge from that pentagon to an outside vertex, combined with a perfect matching of its remaining four vertices, would produce three disjoint edges. Connectivity therefore forces the block to be exactly the pentagon.

For a bipartite block, a vertex cover of size two exists. A cover split between the two sides permits only a double-star forest. A cover on one side, together with minimum degree at least two, forces the graph to be `K_{2,m}`, `m>=2`. Bridges are the remaining edge blocks. Exact block locality gives (6.11), including disconnected graphs and the empty block family.

## Scope of this verdict

The new propositions are complete prose proofs supported by the existing exact capacity theorem and square curve. They are not part of the previously frozen Lean source. “Same law” means one law for all activity vectors at each fixed marginal target; the proof does not assert one unchanged law across different marginal vectors or different exponents.

Reviewed source SHA-256 values:

- `retention-appendix-en.md`: `2f2ab49b107dd089b8533259d76b6b43413b94069ccfa5861759eeb92d5bbf5a`.
- `retention-section-en.md`: `5a1888b962e536f2f2b857c78dbb85c10c2c605b6d33db2623e17a588ff4725c`.
