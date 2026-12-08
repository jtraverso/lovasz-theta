# Compatible reserves and the price of reserving before completion

Research checkpoint, December 8, 2026. Separate from Draft 0.7. The notation and proposed results below are mathematical working material, not a public preprint or a priority claim. CERT means the corresponding formal statements are verified at e97bfe259f4c906e6ae6c0686c4227f90f9b8a57; MATH means the proof is supplied here but the complete statement has not yet received a Lean certificate.

## 1. Two exact budgets

Let $G=(V,E)$ be a finite nonempty simple graph. A unit request is any real symmetric partial matrix with edge entries $t_{ij}\in[-1,1]$; unspecified off-edge entries are free. Write $B_{\rm ad}(G)$ for the least trace budget sufficient for a PSD completion of every request, with the diagonal allowed to depend on the request. Write $B_{\rm res}(G)$ for the least trace budget for a common diagonal, chosen before the request, that permits all completions. Thus $B_{\rm ad}\le B_{\rm res}$. A larger trace budget can always be used by adding nonnegative diagonal mass. The minima exist: the completion constraints can be restricted to the finitely many sign corners by convexity, and bounded trace bounds all PSD entries. The budgets are zero on edgeless graphs. For a nonempty edge set the corresponding trace-one radii are their reciprocals.

**Theorem 1 (CERT, positive budgets).** Every unit request has a PSD completion of trace $B>0$ iff
$$
\sum_{i,j}|Y_{ij}|\le B
$$
for every symmetric edge-supported $Y$ with $I+Y\succeq0$. Consequently
$$
 B_{\rm ad}(G)=\max\{\|Y\|_1:I+Y\succeq0,\ Y_{ij}=0\text{ off the edges}\}.
$$
The maximum exists because $|Y_{ij}|\le1$ and the feasible set is closed. For necessity, test the normalized correction against the completion of the opposite sign request. For sufficiency, project the compact convex trace-one PSD slice onto its ordered edge coordinates and separate an infeasible request $T/B$. Mask and symmetrize the separating functional as $D$; its bound $u$ is positive because the zero edge array is feasible. The rank-one test gives $uI-D\succeq0$, so $Y=-D/u$ is an admissible correction. The norm bound implies $\langle D,T/B\rangle\le u$, contradicting strict separation. Lean: free_completion_budget_iff_sparse_l1.

**Theorem 2 (MATH).** For a fixed diagonal $d\ge0$, all unit edge requests have PSD completions with that diagonal iff
$$
\sum_i d_i S_{ii}\ge \sum_{i\ne j}|S_{ij}|
$$
for every PSD $S$ supported on diagonal and edges. Necessity uses the opposite sign request. For sufficiency, the cone of diagonal-and-edge projections of PSD matrices is closed: for a convergent sequence of projections the diagonals are bounded, hence all entries of the PSD lifts are bounded by their geometric diagonal means. A subsequence converges to a PSD lift. If a partial matrix has no completion, separate it from this closed convex cone; the separator is a symmetric supported matrix $S$, nonnegative on all PSD matrices and thus PSD by the rank-one test. Its negative value on the partial matrix contradicts the displayed inequality. This is the classical polarity of sparse PSD and PSD-completable cones in the present robust-budget formulation; see [1]. This characterization does not reduce to Theorem 1 because the diagonal of $S$ is not required to be constant.

## 2. Composing compatible reserves (CERT)

A patch $p$ has center $c_p$ and nonnegative directed envelope $w_{pj}$, with $w_{p,c_p}=0$. Its active leaves form an independent subset of the prescribed graph, and all active leaves are adjacent to its center. Fix an arbitrary finite family of such patches, allowing repeated centers. Put
$$
 a_p=\left(\sum_j w_{pj}^2\right)^{1/2},\qquad
 d^{(p)}_j=\begin{cases}a_p,&j=c_p,\\w_{pj}^2/a_p,&j\ne c_p,\end{cases}
$$
where the zero patch consumes zero mass. Reserve $d=\sum_p d^{(p)}$ before seeing any request.

For each local request $r_{pj}$ satisfying $|r_{pj}|\le w_{pj}$, use $a_p v_pv_p^T$ with $(v_p)_{c_p}=1$ and $(v_p)_j=r_{pj}/a_p$ elsewhere, plus the nonnegative diagonal residual that restores $d^{(p)}$. On incident edges the entries equal the local requests. On other prescribed edges one of the two active-leaf coordinates vanishes, so the entry is zero. Sum the PSD patches. The diagonal stays fixed, and each prescribed edge receives exactly the sum of its allocated requests. The cost is
$$
 B=2\sum_p\left(\sum_j w_{pj}^2\right)^{1/2}.
$$
This is certified by indexed_star_reserve_compose. The specialization with one patch per vertex and the proportional split of a prescribed symmetric request is compatible_star_box_completion, with the triangle-free version triangleFree_star_box_completion. This is a sufficient budget construction, not a universal optimality claim.

For a triangle-free graph use nonnegative directed edge weights $\alpha_{ij}$ summing to one over the two orientations of each edge, zero elsewhere. Define
$$
\kappa(G)=\min_{\alpha}\sum_i\left(\sum_j\alpha_{ij}^2\right)^{1/2}.
$$
The split set is compact and the objective continuous. Then $B_{\rm res}(G)\le2\kappa(G)$, and every normalized supported PSD correction has norm at most $2\kappa(G)$. For the theta certificate apply this to $\vartheta(G)I+Y\succeq0$. Lean: compatible_split_dual_l1, triangleFree_split_dual_l1, theta_dual_l1_star_split. The infimum is an SOCP; each feasible split provides a valid certificate regardless of solver optimality. It is an instance of the overlapping group norm from latent group lasso [2]. From any nonnegative fractional vertex cover $u$ define $\alpha_{ij}=u_i/(u_i+u_j)$ on edges. Then $\alpha_{ij}\le u_i$ and the row Euclidean norm is at most $u_i\sqrt{\deg i}$. This comparison is certified by fractional_cover_to_star_split. In particular the split method dominates the earlier LP bound.

For $P_4$ the cover bound has factor $2+2\sqrt2$. Assign each end edge to its inner endpoint and divide the middle edge equally. The resulting budget is $2\sqrt5$. It is the exact split optimum: for any split, pair its edge weights with the dual weights $(2,1,2)/\sqrt5$ along the path. The squared sum of weights at each vertex is at most one, so Cauchy--Schwarz yields $\kappa\ge\sqrt5$. The exact completion budget of this path is nevertheless four, as explained below. Hence the compositional SOCP need not be globally optimal.

## 3. Forests: no price of reserving (MATH)

Every edge-sign assignment on a forest is a vertex switching of the all-positive assignment: start with one sign at each component root and propagate signs along the unique paths. If an all-positive unit request has a completion $X$ of minimal trace, conjugating $X$ by diagonal sign matrices gives every sign-corner completion with the same diagonal. Convex combinations give every real request. Thus $B_{\rm res}=B_{\rm ad}$ for forests. More generally the weighted box with bounds $w_e\ge0$ has this same property. The classical chordal PSD completion theorem [3] gives the exact finite optimization for forests: minimize $\sum_i d_i$ over $d\ge0$, $d_i d_j\ge w_{ij}^2$ on edges. This is an SOCP with rotated second-order cone constraints. For $P_4$, the two disjoint end edges force trace at least four, while diagonal one is feasible by the forest criterion.

## 4. Complete bipartite graphs: exact price of a fixed reserve (MATH)

For $K_{p,q}$, let $M$ denote the $p$ by $q$ requested cross block. All entries within a side are free. The minimum trace of a PSD block completion of $M$ is $2\|M\|_*$ (nuclear norm): write a Gram factorization as $M=UV^T$, then minimize $\|U\|_F^2+\|V\|_F^2$; the singular value factorization attains the standard minimum [4]. The maximum over the unit box is attained at a sign corner, by convexity. Hence
$$
 B_{\rm ad}(K_{p,q})=2\max_{M\in\{-1,1\}^{p\times q}}\|M\|_*.
$$
The feasible common diagonals are convex and invariant under all permutations within each side. A common diagonal can therefore be averaged to one hub value $s$ and one leaf value $t$ without changing the trace. More explicitly, for each permuted diagonal and given request use the corresponding inverse-permuted request, and average its permuted completions. A fixed pair $(s,t)$ realizes a cross block precisely when a factorization exists with row norms bounded by $\sqrt{s}$ and $\sqrt{t}$ on the two sides; add diagonal residuals to make the norms equal to the prescribed values. This is equivalent to $\gamma_2(M)\le\sqrt{st}$, where $\gamma_2$ is the max-norm [4]. Consequently
$$
 B_{\rm res}(K_{p,q})=2\sqrt{pq}\max_{M\in\{-1,1\}^{p\times q}}\gamma_2(M).
$$
Here the same fixed diagonal works for the entire box, since completions of its corners have that diagonal and can be mixed.

**Theorem 3 (MATH).** For $m\ge2$,
$$
 B_{\rm ad}(K_{2,m})=2\sqrt2\bigl(\sqrt{\lfloor m/2\rfloor}+\sqrt{\lceil m/2\rceil}\bigr),\qquad
 B_{\rm res}(K_{2,m})=4\sqrt m.
$$
The budgets differ strictly iff $m$ is odd.

**Proof of the adaptive formula.** By switching leaves, every sign cross block can be written with first row all ones and second row having $k$ positive and $m-k$ negative entries. The two eigenvalues of $MM^T$ are $2k$ and $2(m-k)$. The nuclear norm is the sum of their square roots. Maximizing their sum over integers $k$ gives the balanced split, by concavity or by maximizing $k(m-k)$. Equivalently, an elementary Gram proof avoids SVD. If $h_0,h_1$ are the two hub vectors, set $h_\pm=(h_0\pm h_1)/\sqrt2$. Positive-type leaves have inner product $\sqrt2$ with $h_+$ and zero with $h_-$; negative-type leaves have the reverse constraints. Let $a=\|h_+\|^2$ and $b=\|h_-\|^2$. The total squared norms are at least $a+b+2k/a+2(m-k)/b$ by Cauchy--Schwarz, with terms for empty types omitted. AM--GM gives the claimed lower bound for the pattern. Orthogonal $h_+$ and $h_-$ with squared norms $\sqrt{2k}$ and $\sqrt{2(m-k)}$, and leaves along their required axes, attain the bound. The empty-type cases set the unused vector to zero. Pad the trace for the lesser-cost corners and use convexity.

**Proof of the reserved formula.** Average the common diagonal by the automorphisms to a hub mass $s$ and a leaf mass $t$. There exists a sign corner with both leaf types because $m\ge2$. Let $x$ be the inner product of the two hub vectors in its completion. Cauchy--Schwarz applied to their sum and a positive-type leaf, and to their difference and a negative-type leaf, gives
$$
 4\le(2s+2x)t,\qquad 4\le(2s-2x)t.
$$
Adding yields $st\ge2$. Thus $2s+mt\ge2\sqrt{2mst}\ge4\sqrt m$. For sufficiency choose orthogonal hub vectors of squared norm $s=\sqrt m$. For each leaf, its two prescribed inner products in the unit box determine its projection onto the hub span, of squared norm at most $2/s$. Add a perpendicular component to make its squared norm exactly $t=2/s$. The entire diagonal is fixed before the request and the trace is $4\sqrt m$. Finally, $(\sqrt{k}+\sqrt{m-k})^2\le2m$ with equality iff $k=m-k$. This gives strict inequality for odd $m$. For $m=1$ the graph is a star and both budgets equal $2\sqrt2$.

In particular $K_{2,3}$ has budgets $4+2\sqrt2$ and $4\sqrt3$. The reserve price is $4\sqrt3/(4+2\sqrt2)>1$ (about 1.0146). This is an exact separation, not merely a difference between two upper bounds.

**Further family (MATH).** If $p\ge2$ and $q\ge2^{p-1}$, then $B_{\rm res}(K_{p,q})=2p\sqrt q$. Indeed choose a sign request containing a representative of every sign column up to an overall sign, and average the fixed diagonal within each side as above. For each representative $z\in\{\pm1\}^p$, with hub Gram matrix $A$ of diagonal $s$, Cauchy--Schwarz gives $p^2\le t z^TAz$. Average over all sign classes to obtain $st\ge p$. The resulting lower bound $ps+qt\ge2p\sqrt q$ is attained by orthogonal hub vectors and leaf projections, with $s=\sqrt q$ and $t=p/\sqrt q$. For any sign matrix, $\|M\|_*\le\sqrt p\,\|M\|_F=p\sqrt q$, with equality iff $MM^T=qI_p$. Thus within this range the two budgets coincide exactly when there exists a rectangular sign matrix with pairwise orthogonal rows. In particular odd $q$ gives strict inequality. This relates the equality problem to partial Hadamard matrices and classical max-/trace-norm gaps rather than a new claim of such a gap in matrix norm theory.

## 5. Scope and literature gate

The exact adaptive criterion and compositional reserve/split bounds are Lean-certified in this round. The fixed-diagonal polar criterion, forest equality, exact complete bipartite formulas, and equality criterion are proofs in mathematical prose only. They must not be counted as kernel-verified results. They give a concrete research direction: characterize the graph classes where $B_{\rm res}=B_{\rm ad}$, optimize the largest possible ratio, and find sharp nontrivial structural bounds beyond compatible stars. They also show why the manuscript should distinguish a formalization of Slater from a mathematical investigation of robust completion.

Relevant prior art includes:
1. Y. Zheng et al., Chordal decomposition in operator-splitting methods for sparse semidefinite programs, Mathematical Programming, DOI 10.1007/s10107-019-01366-3 (dual sparse PSD and completion cones).
2. G. Obozinski, L. Jacob, J.-P. Vert, Group Lasso with Overlaps: the Latent Group Lasso approach, arXiv:1110.0413 (overlapping group norm and its optimization).
3. R. Grone, C. R. Johnson, E. M. Sá, H. Wolkowicz, Positive definite completions of partial Hermitian matrices, LAA 58 (1984), 109--124, DOI 10.1016/0024-3795(84)90207-6; M. Laurent, The real positive semidefinite completion problem for series-parallel graphs, LAA 252 (1997), 347--366, DOI 10.1016/0024-3795(95)00741-5.
4. N. Srebro, A. Shraibman, Rank, Trace-Norm and Max-Norm, COLT 2005, 545--560, DOI 10.1007/11503415_37 (factorization characterizations and norm gaps).
5. G. Nævdal, H. J. Woerdeman, Cone Inclusion Numbers, SIAM J. Matrix Anal. Appl. 19 (1998), 613--639, DOI 10.1137/S0895479896296908 (completion cone inclusion numbers and complete bipartite patterns).

These antecedents make it inappropriate to claim mathematical priority for general cone polarity, the overlapping group norm, chordal completion, or the max-/trace-norm factorization. The specific graph-budget formulations, compositional use of reserved diagonals, and exact budget comparisons merit a targeted novelty review. The paper should not claim a new general Slater theorem. The current Draft 0.7 is unchanged.


## December 8 certification update

The full 137-query audit at 9c2bcd720c509b1bf6e27fb1ae47b89ab9618e06 ([CI](https://github.com/jtraverso/lovasz-theta/actions/runs/48087301623)) now certifies the two budget criteria, indexed reserve construction, weighted forest equality, exact two-hub sign costs and both exact K_{2,m} thresholds for m>=2, with strict inequality iff m is odd. The common-diagonal lower bound uses averaging of mixed leaf pairs rather than automorphism averaging. The general bipartite upper construction is also certified. The general trace/max-norm identities and partial Hadamard equivalence are still mathematical proofs. Earlier MATH markers for the certified thresholds and forest equality are superseded by this update. Draft 0.8 integrates the results.
