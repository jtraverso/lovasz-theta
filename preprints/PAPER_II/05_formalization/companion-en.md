# Formal companion to *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*

**Juan Pablo Traverso Gianini · Paper II · Preprint 1.0 · December 8, 2026**

DOI: [10.5281/zenodo.24988172](https://doi.org/10.5281/zenodo.24988172)  
Repository: [jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta), `preprints/PSD-EDMONDS-II`

## 1. From the manuscript to the formal statements

The vertex set is a finite type $V$. A vector of edge weights has one coordinate for each unordered edge of the simple graph $G$. In Lean, $A$ denotes the correction $Y$ of the paper. The hypotheses are Hermitian symmetry over the reals, positive semidefiniteness of $I+A$, and the support condition `Supported G A`. This condition forces a zero diagonal and permits zero on every edge. The subtype indexing a principal block may be empty. The section and theorem numbers below refer to [Paper II](../01_manuscript/paper-ii-en.md).

**Theorem 1.1.** The degree inequality follows by evaluating the quadratic form of $I+A$ on a vector constructed from one row. For an odd set of vertices, the spectral moment bound applies to the corresponding principal block. The trace of its square counts both orientations of each internal edge. Together these estimates put the squared edge vector in the matching polytope. In the other direction, the adjacency matrix of a matching realizes its incidence vector. A triangle admits a feasible correction with incident squared mass two at each of its vertices. These three steps give the equivalence in `psdSquares_convexHull_eq_iff`. The identification of the matching inequalities with the convex hull of incidence vectors uses `MatchingPolytope.edmonds_matching_polytope`. [Edmonds development](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab)

**Lemma 2.1 and Proposition 3.1.** The two scalar inequalities bound the second moment by twice each of the positive and negative eigenvalue counts, with multiplicities. Equality in the smaller bound makes every scalar slack in the corresponding sum vanish. This gives the three possible eigenvalues in `moment_square_eq_inertia_iff`. On a saturated odd block of order $2k+1$, the eigenvalues $-1,0,1$ have multiplicities $k,1,k$. The development proves the equivalence with saturation, the identity $A[S]^3=A[S]$, and the rank $k+1$ of $I_S+A[S]$. The observation following Proposition 3.1 is proved in the manuscript. Membership in the induced matching polytope gives a matching of size $k$. The manuscript derives the minimum rank $k+1$ directly from the trace bound and Cauchy–Schwarz; no result of Lu, Wu, and Zhou is required for this conclusion.

**Corollary 5.1 and Theorem 5.2.** A matching attains a given real linear objective both on the matching polytope and on the squared image, including when some weights are negative. Unit weights give the maximum squared Frobenius norm $2\nu(G)$. For $r\ge2$, raising each squared coordinate to $r/2$ decreases or preserves its value and fixes the matching vectors. For $0<r<2$, the two-leaf-star construction at any vertex of degree at least two violates a degree inequality. When the maximum degree is at most one, the two-by-two edge blocks realize the full cube independently.

**Theorem 5.3.** On a star the squared image is a simplex. The formal characterization uses the equivalent local condition that each edge has an endpoint of degree at most one. A path on four distinct vertices supplies the obstruction. The midpoint of two matching vectors has no squared realization. This applies even when the path has a chord, because every coordinate outside the chosen path vanishes. The proof of this obstruction is `embedded_three_edge_path_obstruction`.

**Corollary 6.1.** The statements `sum_abs_eq_twice_edge_abs` and `exists_matching_entrywise_bound` give the ordered entrywise estimate $\sum_{i,j}|A_{ij}|\le2\sqrt{m\nu(G)}$. Paper I, Theorem 10.1, identifies the maximum on the left with the adaptive budget. In §6, the manuscript proves the equality criterion (6.2) and works out the partial Hadamard criterion for complete bipartite graphs, the forest estimate, and the value of the budget on $P_4$. These last statements are proved in prose. [Paper I](https://doi.org/10.5281/zenodo.24973117)

## 2. Verification and declaration index

The audited Lean source is commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`. The environment pairs Lean 4.35.0-rc3 with mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`. The build succeeded and the audit printed 72 distinct declarations. For 71, the exact dependencies are `[propext, Classical.choice, Quot.sound]`, corresponding to propositional extensionality, classical choice, and quotient soundness. For `twoLeafStar_noTriangle` the exact list is `[propext, Quot.sound]`. There are zero occurrences of `sorryAx` among the reported dependencies. [Frozen source](SOURCE.md) · [Verification run](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Audit queries](https://github.com/jtraverso/edmonds-matching-polytope/blob/94dd85abf873f58861bb0ab5bd24a83079c7a149/MatchingPolytope/PSDAudit.lean) · [Exact transcript](../04_integrity/axiom-audit-72.txt)

The names below belong to the namespace `PSDEdmonds` and are grouped by source module.

### PSDMoments

`square_le_positive_indicator`, `square_le_negative_indicator`, `moment_square_bound`.

### PSDMatrix

`trace_pow_eq_sum_eigenvalues`, `eigenvalue_ge_neg_one`, `trace_square_bound`, `trace_cube_zero_of_triple_zero`, `trace_square_eq_entry_square`, `entry_square_bound`, `row_square_bound`, `principal_entry_square_bound`.

### PSDEdmonds

`supported_triple_zero`, `edgeSquare_pair`, `edgeSquare_nonneg`, `row_eq_inner_cut`, `row_eq_cut`, `double_inner_edges`, `squares_mem_matchingPolytope`, `convex_psdSquares_subset`, `psd_one_add_of_row_sum_le_one`, `matchingVectors_subset_psdSquares`, `psdSquares_convexHull_eq_matchingPolytope`.

### PSDConsequences

`triangle_binary_witness`, `triangle_obstruction`, `psdSquares_convexHull_eq_iff`, `weightValue_smul_add`, `matching_optimizer_is_psd_optimizer`, `matchingVectors_finite`, `exists_common_weighted_optimizer`.

### PSDPowers

`matchingPolytope_downward`, `matchingPolytope_coordinate_le_one`, `matchingVectors_binary`, `square_rpow_eq_abs_rpow`, `binary_fixed_by_power`, `matchingVectors_subset_powerVectors`, `powerVectors_subset_matchingPolytope`, `power_convexHull_eq_matchingPolytope`, `power_convexHull_eq_iff`, `half_power_mass_gt_one`.

### PSDSharpness

`twoLeafStar_noTriangle`, `twoLeafStar_power_obstruction`, `power_threshold_uniform`.

### PSDFrobenius

`trace_square_eq_twice_edge_square`, `sum_incidence_eq_card`, `exists_matching_trace_optimizer`.

### PSDInertia

`positiveCount_cast`, `negativeCount_cast`, `moment_square_bound_inertia`, `positive_slack_zero_iff`, `negative_slack_zero_iff`, `moment_square_eq_inertia_iff`.

### PSDBlossom

`odd_moment_saturation`, `cube_eq_self_of_trinary_spectrum`, `saturated_blossom_cube_eq`, `blossom_saturation_iff_spectrum`.

### PSDClassification

`all_edges_matchingVector_of_degree_le_one`, `embedded_two_leaf_power_obstruction`, `power_convexHull_eq_iff_degree`, `power_convexHull_classification`.

### PSDStarSufficiency

`noTriangle_of_leaf_endpoint`, `psd_one_add_of_leaf_endpoint`, `psdSquares_eq_of_leaf_endpoint`.

### PSDRawPath

`saturated_row_mulVec`, `embedded_three_edge_path_obstruction`.

### PSDStarClassification

`leaf_endpoint_of_psdSquares_eq`, `psdSquares_eq_iff_leaf_endpoint`.

### PSDDegreeOne

`matchingPolytope_eq_unitCube_of_degree_le_one`, `powerVectors_eq_unitCube_of_degree_le_one`.

### PSDBlossomRank

`rank_one_add_of_trinary_spectrum`, `saturated_blossom_shifted_rank`.

### PSDAdaptiveBound

`sum_abs_eq_twice_edge_abs`, `exists_matching_entrywise_bound`.

## 3. Reproducing the checks

The [source archive](psd-edmonds-lean-94dd85a.zip) contains the audited sources and the dependency lockfile. With the pinned Lean toolchain, run the following commands in its project root. The first downloads mathlib's compiled dependencies. The second builds the imported modules. The third runs the axiom queries and prints the exact dependencies in the transcript.

```sh
lake exe cache get
lake build MatchingPolytope.PSDAudit
lake env lean MatchingPolytope/PSDAudit.lean
```

A separate Python check verifies the four cubic factorizations with rational arithmetic. It enumerates all 1,100 labelled graphs of orders zero through five. Among these, 440 are triangle-free, 148 are star forests, and 44 have maximum degree at most one. For the section of $P_4$ drawn in Figure 1, the script checks the principal-minor criterion at 289 rational points. At the midpoint of the segment joining the two matching vectors, the determinant is $-1/4$ for every choice of signs. [Script](../03_reproducibility/check_examples.py) · [Output](../02_validation/examples.txt)
