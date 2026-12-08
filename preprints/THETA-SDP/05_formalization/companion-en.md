# Formal companion to *Robust positive semidefinite completion: compatible reserves and attained duality in Lean*

**Juan Pablo Traverso Gianini · Paper I · Preprint 1.0.1 · December 8, 2026**

DOI: [10.5281/zenodo.24973117](https://doi.org/10.5281/zenodo.24973117).

## 1. Scope and verification

The Lean development establishes attained conic and matrix duality, the theta and Max-Cut specializations, and dual criteria for adaptive and reserved PSD completion. It also checks the hypotheses and constructions behind the exact forest, complete-split, and two-hub results. Section and theorem numbers below refer to Paper I. Table 1 identifies all 153 declarations in the audit.

The verified source is commit `33586aeee4a7133917566e8211d2c3f6302a6051`, with Lean 4.36.0 [1] and mathlib [2] at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The full library build and the 153 axiom queries succeeded in the public verification run. The published transcript gives the exact set `[propext, Classical.choice, Quot.sound]` for every declaration. These are propositional extensionality, classical choice, and soundness of quotients. The audit contains zero occurrences of `sorryAx` in those dependency lists. [Frozen source][source] · [Verification run][ci] · [Audit queries][queries] · [Printed results][out]

### From separation to sparse certificates

The supporting-point argument in Lemma 2.1 uses mathlib's `geometric_hahn_banach_of_nonempty_interior_point`. In Theorem 2.2 the finite supremum enters through `conic_exists_support_sup` and `attained_conic_dual_of_local_lift_sup`. For Theorem 2.3, `conic_slater_local_lift` constructs the perturbations in the range of the equality map. This permits redundant equality coordinates. The separation argument and the extension of the resulting functional give `conic_slater_dual_bddAbove`. [Supporting-point theorem in mathlib][sep]

The matrix form of the finite-supremum theorem is `attained_matrix_slater_bddAbove` (Theorem 1.1). Under compactness, `attained_matrix_slater` also yields a primal optimizer. Its graph and elliptope instances give Corollaries 4.1 and 5.1. The normalized rank-one test uses $vv^T/(v^Tv)$ for $v\ne0$. The weighted Laplacian objective in `maxCut_sdp_attained` permits arbitrary symmetric real weights. The graph-cut interpretation in §5 uses nonnegative weights.

A second route to the theta certificate uses separation on the graph coordinates themselves. A box of radius $1/n^2$ about the trace-one feasible point and a common lower bound $L$ for the objective yield a supporting functional $(\ell,\beta)$ with $\beta>0$. If $H$ represents its edge coordinates, the matrix $Y=-(H+H^T)/(2\beta)$ has the prescribed support. The rank-one test gives dual feasibility. The audited declarations are `exists_weighted_edge_support` and `exists_matrix_dual_certificate`. Both ordered copies of every edge occur in the theta equality map.

### Perturbation boxes and compatible reserves

The diagonal interval criterion (6.3) is `robust_diagonal_center_psd_iff`. The local multiplier bound in Theorem 6.4 is `edge_dual_l1_bound_local`. The declarations for Proposition 6.5 give the entrywise and geometric-mean estimates and the resulting global bound. The spectral comparison and its equality-implies-regular direction are `twice_edges_le_card_spectralRadius` and `regular_of_twice_edges_eq_card_spectralRadius`. The converse uses the maximum-degree argument in §6.3. Corollary 6.7 specializes the bounds to theta.

For Theorem 7.1, `weighted_diagonal_box_budget_iff` and `diagonal_box_reserve_budget_iff` give the exact thresholds and `weighted_laplacian_psd` supplies the witness. The equality case is `diagonal_center_eq_rows_of_full_budget`. Corollary 7.2 gives the exact optimized graph radius. For Theorem 7.3, `star_completion_fixed_diagonal` constructs a completion with the chosen diagonal, and `star_fixed_diagonal_box_completion_iff` characterizes the whole box. The statements `star_row_completion_iff` and `star_box_completion_iff` allow the diagonal to vary. Formula (7.9) is the positive square-root form of `uniform_star_completion_iff`.

Lemma 8.1 gives a squared row estimate on an independent neighborhood. The fractional-cover inequality of Corollary 8.3 follows by summing row estimates. In Theorem 9.1, `indexed_star_reserve_compose` sums compatible local patches. The graph and fractional-cover specializations are `triangleFree_star_box_completion` and `fractional_cover_to_star_split`. Together with the adaptive budget criterion, `theta_dual_l1_star_split` gives (10.4).

### Exact budgets and graph classes

The adaptive criterion (Theorem 10.1) is `free_completion_budget_iff_sparse_l1`. For a fixed diagonal, `fixed_partial_completion_iff` tests a single request and `reserved_diagonal_iff_sparse_psd` tests the full edge box (Theorem 10.2). The forest case is `forest_weighted_reserve` together with `forest_reserved_iff_adaptive`.

For the chordal conclusion (Corollary 11.2), the formal hypothesis is simplicial elimination on induced subgraphs. The PSD pivot, sparse clique pairing, and completion theorems yield `elimination_weighted_reserve` and `elimination_reserved_iff_adaptive`. The adapter `simplicialElimination_of_order` accepts a perfect elimination order, and `split_simplicialElimination` supplies the hypothesis for split graphs. The implication from ordinary chordality to the existence of this order uses the classical graph-class theorem. Its separately registered Lean proof [7] uses another toolchain. Statements with positive trace cover positive budgets. The edgeless graph or the zero envelope has budget zero by direct completion.

For Proposition 11.3, `diagonal_sub_ones_psd_iff` proves the matrix criterion and `elimination_reserved_diagonal_iff_reciprocals` applies it to cliques. The change of variables and the independent-side minimization are `reciprocal_diagonal_change` and `split_profile_leaf_minimum`. The manuscript identifies the maximal cliques of a split partition. For Proposition 11.4 the code uses the direct lower and upper certificates `completeSplit_negative_trace_lower` and `completeSplit_reserved_upper`.

In Theorem 11.5 the two-hub graph is encoded by the cross block on `Bool ⊕ J`. Two declarations give the exact cost of a sign corner, `twoHub_pattern_trace_lower` and `twoHub_pattern_attains_cost`. The adaptive threshold `twoHub_adaptive_exact` uses an upper bound on the trace. Adding nonnegative diagonal mass gives the exact-trace version used in the manuscript. The common-diagonal threshold is `twoHub_reserved_exact`. Strict separation for odd orders of the leaf part is `twoHubCost_lt_reserve_iff_odd`. The general bipartite upper construction is `bipartite_reserved_upper`.

The written proofs provide the general nuclear-norm, max-norm, and cone-inclusion identities, the partial Hadamard criterion and its arithmetic obstruction (§11.3), and the cycle formula (§11.4). The auxiliary optimization and minimum-existence conclusions use the arguments given in the manuscript. Table 1 specifies the scope of the Lean audit.

## 2. Index of audited declarations

All names belong to the namespace `ThetaSDP`. In the last column $\mathcal A_0$ means the exact list `[propext, Classical.choice, Quot.sound]`. The fully qualified name `ThetaSDP.exists_dual_certificate` distinguishes the graph-specific theorem from the corresponding name in Mu's library [3].

| Statement or ingredient | Lean declarations | Axioms |
|---|---|---|
| Trace-one entry bound and compactness | `entry_mem_Icc`, `feasible_isCompact` | $\mathcal A_0$ |
| Theta primal attainment and upper certificates | `exists_theta_maximizer`, `theta_le_of_majorant` | $\mathcal A_0$ |
| Nondegenerate support | `support_positive_objective` | $\mathcal A_0$ |
| Uniform PSD perturbation | `psd_diagonal_add_of_entry_bound` | $\mathcal A_0$ |
| Original theta hypograph | `box_mem_hypograph`, `exists_edge_support` | $\mathcal A_0$ |
| Trace-one rank-one test | `psd_of_nonneg_on_trace_one` | $\mathcal A_0$ |
| Original theta dual attainment | `ThetaSDP.exists_dual_certificate` | $\mathcal A_0$ |
| All-ones matrix and cardinality bounds | `posSemidef_allOnes`, `objective_allOnes`, `theta_le_card` | $\mathcal A_0$ |
| General graph objective: primal attainment and support | `exists_matrixOpt_maximizer`, `exists_weighted_edge_support` | $\mathcal A_0$ |
| General graph objective: original duality proof | `matrixOpt_le_of_dual_certificate`, `exists_matrix_dual_certificate`, `matrixOpt_isLeast_dual` | $\mathcal A_0$ |
| Theta specialization | `matrixOpt_allOnes` | $\mathcal A_0$ |
| Interval and graph-box criteria | `robust_diagonal_psd_iff`, `edge_box_psd_iff` | $\mathcal A_0$ |
| Conic hypograph support and local lift | `conic_exists_support`, `attained_conic_dual_of_local_lift` | $\mathcal A_0$ |
| Slater, onto and general equality maps | `attained_conic_dual_surjective`, `attained_conic_dual` | $\mathcal A_0$ |
| Normalized support bound | `normalized_support_l1_bound` | $\mathcal A_0$ |
| Positive definite margin and interior | `posDef_has_scalar_margin`, `posDef_mem_symmetricPSD_interior` | $\mathcal A_0$ |
| Matrix adjoint and attained Slater | `matrixAdjoint_pairing`, `attained_matrix_slater` | $\mathcal A_0$ |
| Compact elliptope and diagonal duality | `elliptope_isCompact`, `elliptope_attained_dual` | $\mathcal A_0$ |
| Max-Cut relaxation | `maxCut_sdp_attained` | $\mathcal A_0$ |
| Bounds on dual coefficients | `optimal_multiplier_l1_of_box`, `edge_dual_l1_bound`, `exists_theta_dual_l1_bound` | $\mathcal A_0$ |
| Graph equality rows and compactness | `graphEqualities_iff`, `graph_symmetric_feasible_isCompact` | $\mathcal A_0$ |
| Graph duality from Slater | `graph_dual_via_slater` | $\mathcal A_0$ |
| Spectral shift and interval test | `scalar_sub_smul_psd_iff`, `nonneg_envelope_psd_iff_radius` | $\mathcal A_0$ |
| Positive graph spectral radius | `graphSpectralRadius_pos_of_edge` | $\mathcal A_0$ |
| Exact spectral box and radius | `edge_box_psd_iff_spectralRadius`, `edge_box_sharp_radius` | $\mathcal A_0$ |
| Spectral theta certificate bound | `exists_theta_dual_spectral_bound` | $\mathcal A_0$ |
| PSD entry bound and entrywise dual estimate | `psd_abs_entry_le_diag_mean`, `edge_dual_abs_entry_le` | $\mathcal A_0$ |
| Global objective lower bound and PSD correction | `edgeCorrection_psd_of_global_lower`, `edgeCorrection_abs_le_of_global_lower` | $\mathcal A_0$ |
| Oriented-edge counting and global norm bound | `supported_l1_le_edge_count`, `edge_dual_l1_bound_global_elementary` | $\mathcal A_0$ |
| Elementary theta certificate bounds | `theta_dual_l1_edge_count`, `exists_theta_dual_edge_count_bound` | $\mathcal A_0$ |
| Mean-degree spectral comparison and equality | `twice_edges_le_card_spectralRadius`, `regular_of_twice_edges_eq_card_spectralRadius`, `global_elementary_le_spectral` | $\mathcal A_0$ |
| Localized graph perturbation estimate | `edge_dual_l1_bound_local` | $\mathcal A_0$ |
| Finite-supremum support and local duality | `conic_exists_support_sup`, `attained_conic_dual_of_local_lift_sup` | $\mathcal A_0$ |
| Finite-dimensional range lift and conic Slater | `conic_slater_local_lift`, `conic_slater_dual_sup`, `conic_slater_dual_bddAbove` | $\mathcal A_0$ |
| Matrix Slater at a finite supremum | `attained_matrix_slater_bddAbove` | $\mathcal A_0$ |
| General diagonal-center interval criterion | `robust_diagonal_center_psd_iff` | $\mathcal A_0$ |
| Weighted Laplacian and exact diagonal budget | `weighted_laplacian_psd`, `weighted_diagonal_box_budget_iff`, `diagonal_center_eq_rows_of_full_budget` | $\mathcal A_0$ |
| Optimized graph radius and comparison | `graph_adaptive_box_iff`, `graph_adaptive_sharp_radius`, `scalar_radius_le_adaptive_radius` | $\mathcal A_0$ |
| PSD squared and geometric entry bounds | `psd_entry_sq_le_diag_product`, `psd_abs_entry_le_diag_geom`, `diag_geom_le_diag_mean`, `edge_dual_abs_entry_geometric` | $\mathcal A_0$ |
| Independent neighborhood row estimates | `sparse_psd_row_sq_le`, `sparse_psd_row_l1_le`, `sparse_psd_l1_le_sqrt_degrees`, `theta_dual_l1_triangleFree` | $\mathcal A_0$ |
| Fractional vertex cover estimates | `supported_symm_l1_le_fractional_cover`, `theta_dual_l1_fractional_cover` | $\mathcal A_0$ |
| Trace budget with a prescribed diagonal reserve | `diagonal_box_reserve_budget_iff` | $\mathcal A_0$ |
| Star trace and free-diagonal completion | `star_row_trace_sq_bound`, `star_row_completion_iff`, `star_box_completion_iff`, `uniform_star_completion_iff` | $\mathcal A_0$ |
| Fixed-diagonal completion before the request | `star_completion_fixed_diagonal`, `star_fixed_diagonal_box_completion_iff` | $\mathcal A_0$ |
| Compatible reserve costs and local patches | `starReserveDiag_sum`, `starReserveDiag_optimal_cost`, `compatible_star_patch`, `psd_sum_patches` | $\mathcal A_0$ |
| Composition and edge splitting | `compatible_star_reserve_compose`, `compatible_star_box_completion`, `triangleFree_star_box_completion` | $\mathcal A_0$ |
| Completion and sparse norm estimates | `correction_l1_of_unit_completion`, `compatible_split_dual_l1`, `triangleFree_split_dual_l1`, `theta_dual_l1_star_split` | $\mathcal A_0$ |
| Indexed patches and comparison with LP | `indexed_star_reserve_compose`, `fractional_cover_to_star_split` | $\mathcal A_0$ |
| Adaptive projection and polarity | `completionProjection_compact`, `completionProjection_convex`, `completionMask_functional_pairing`, `free_completion_budget_iff_sparse_l1` | $\mathcal A_0$ |
| Fixed-diagonal projection and polarity | `completionDiagProjection_compact`, `completionDiagProjection_convex`, `completionDiagMask_functional_pairing`, `fixed_partial_completion_iff`, `supported_pairing_diag_edges`, `reserved_diagonal_iff_sparse_psd` | $\mathcal A_0$ |
| Forest bridge correlations | `bridge_cut_sign`, `bridge_correlation_patch`, `psd_entry_product`, `forest_unit_correlation` | $\mathcal A_0$ |
| Weighted forest reserves | `forest_weighted_reserve`, `forest_reserved_iff_adaptive` | $\mathcal A_0$ |
| Exact two-hub corner trace | `twoHub_partition`, `twice_sqrt_le_half_add`, `twoHub_pattern_trace_lower`, `twoHub_type_patch`, `twoHub_pattern_attains_cost` | $\mathcal A_0$ |
| Convex box and balanced cost | `unit_box_of_corners`, `twoHubCost_le_balanced`, `sign_switch_psd`, `twoHub_sign_completion_upper`, `twoHubCompletionSet_convex`, `twoHub_adaptive_upper`, `twoHub_adaptive_exact_of_balanced` | $\mathcal A_0$ |
| Common bipartite reserve | `bipartite_reserved_upper`, `twoHub_mixed_pair_budget`, `twoHub_reserved_lower`, `twoHub_reserved_exact` | $\mathcal A_0$ |
| Exact adaptive threshold and parity | `exists_twoHub_balanced_partition`, `twoHub_adaptive_exact`, `twoHubCost_le_reserve`, `twoHubCost_eq_reserve_iff_even`, `twoHubCost_lt_reserve_iff_odd` | $\mathcal A_0$ |
| Sparse PSD pivot and clique tests | `psd_pivot_residual`, `clique_vector_pairing_nonneg`, `sparse_psd_pairing_of_cliques` | $\mathcal A_0$ |
| Completion under simplicial elimination | `partial_completion_of_cliques`, `elimination_weighted_reserve`, `simplicialElimination_of_order` | $\mathcal A_0$ |
| Reciprocal matrix criterion and complete-split bounds | `diagonal_sub_ones_psd_iff`, `completeSplit_negative_trace_lower`, `completeSplit_reserved_upper` | $\mathcal A_0$ |
| Elimination for split graphs and reciprocal clique budget | `split_simplicialElimination`, `elimination_reserved_iff_adaptive`, `elimination_reserved_diagonal_iff_reciprocals` | $\mathcal A_0$ |
| Independent-side reciprocal cost and coordinate change | `reciprocal_leaf_cost_lower`, `reciprocal_leaf_cost_attained`, `split_profile_leaf_minimum`, `reciprocal_diagonal_change` | $\mathcal A_0$ |

*Table 1. Audited declarations and their axiom dependencies.*

## 3. Reproducibility

From a checkout of the frozen source, use the toolchain specified in `lean-toolchain`. The following commands build the library and print the declarations' axiom dependencies.

~~~sh
git clone https://github.com/jtraverso/lovasz-theta.git theta-sdp
cd theta-sdp
git checkout --detach 33586aeee4a7133917566e8211d2c3f6302a6051
lake exe cache get
lake build ThetaSDP
lake env lean ThetaSDP/Audit.lean
~~~

The audit script imports the modules and runs the 153 individual `#print axioms` commands. The workflow checks the declaration count and tests that each dependency list is a subset of the three classical axioms. The exact lists reported in Table 1 come from the printed output. The Paper I distribution includes that output in `04_integrity/axiom-audit-153.txt`.

## 4. Attribution and related developments

Mu [3] obtains certificates for each $t>\vartheta(G)$ in `approx_dual` and extracts a convergent subsequence in `exists_dual_certificate`. The construction audited here uses a supporting functional at the optimum. Qatlib [4] formalizes dual attainment for complex Hermitian SDPs with primal Slater feasibility and a finite supremum. Chen [5] treats conic inequalities under generalized Slater with linearly independent affine equality rows. The real conic theorem of Paper I allows redundant equality rows by lifting perturbations in the image of the constraint map.

The orthonormal bound for theta and the capacity of the pentagon have a separate earlier formalization [6]. The generalized Mycielski development uses the earlier theta specialization at revision `a5cacd7` for strict vector coloring. Its verification run checked 76 declarations. The 153 declarations in Table 1 belong to the frozen Paper I source. [Mycielski source][myc] · [Mycielski verification][myc-ci]

## References

1. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, LNCS 12699, 2021, 625–635. [DOI](https://doi.org/10.1007/978-3-030-79876-5_37).

2. The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, 367–381. [DOI](https://doi.org/10.1145/3372885.3373824).

3. J. Mu. *LovaszTheta*. Lean library, revision 37019ecfa2c34ce22c8a9fe9f54e97efb01c71df. [Duality.lean](https://github.com/jinshanmu/LovaszTheta/blob/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df/Lean/LovaszTheta/Duality.lean#L129-L277).

4. Qatlib project. Semidefinite duality and diamond norm optimization. Lean library documentation, module `Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality`, especially `Program.primalSlater_dual_attained`. [Documentation](https://quantum-atlas-ai.github.io/qatlib/docs/Qatlib/Concepts/SdpDuality/StrongDuality/SdpDuality.html) (accessed December 8, 2026).

5. S. Chen. Conic strong duality under generalized Slater. Prove2Me, August 13, 2026, declaration `ConvexOptimization.conic_slater_strong_duality`. [Formalization](https://prove2.me/theorems/78641e60-4f5b-4ab6-bcc6-786f0c71b904).

6. J. P. Traverso Gianini. *Lovász's bound on the Shannon capacity*. Lean formalization, 2026. [Source](https://github.com/jtraverso/lovasz-theta/tree/2d506b5abca378d9133b5e3f1264a5316843c9a7).

7. J. P. Traverso Gianini. *Chordal, split, threshold and cograph structure*. Lean formalization of the classical graph-class results, 2026. [Source revision ed65dcd](https://github.com/jtraverso/chordal-split-threshold-graphs/tree/ed65dcdc7339767d3e8e412420abbf54eae65ddb) · [Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000006&version=1).

[source]: https://github.com/jtraverso/lovasz-theta/tree/33586aeee4a7133917566e8211d2c3f6302a6051
[ci]: https://github.com/jtraverso/lovasz-theta/actions/runs/48111519891
[queries]: https://github.com/jtraverso/lovasz-theta/blob/33586aeee4a7133917566e8211d2c3f6302a6051/ThetaSDP/Audit.lean
[out]: https://github.com/jtraverso/lovasz-theta/blob/a2b0e9829f60a3977a6f81e5345c3687c117d8b6/preprints/THETA-SDP/04_integrity/axiom-audit-153.txt
[sep]: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L149-L192
[myc]: https://github.com/jtraverso/generalized-mycielski-theta/tree/f0464861030c54f1021b1955b4e84526e2f72be9
[myc-ci]: https://github.com/jtraverso/generalized-mycielski-theta/actions/runs/48045639942
