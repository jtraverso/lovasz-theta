# Manuscript statement coverage — Preprint 1.0.2

The 38 proved entries include three main-theorem summaries and one numbered example; they are not a count of independent new results. Conjecture 7.1 is listed separately. The preserved baseline map also covers unnumbered examples, tables, structural facts in Section 7, and the appendices.

All 625 selected Lean interfaces are public and were checked through `import PaperIV`. Their exact types and source links are in [the manuscript API](../05_formalization/source/audit/export/MANUSCRIPT-EXPORTED-API.md). The complete proof catalog, including support libraries and private helpers with their original visibility, is [THEOREMS.md](../05_formalization/source/audit/export/THEOREMS.md).

See the [independent delta review](SEMANTIC-DELTA-REVIEW.md) and [historical full semantic map](semantic-baseline/FINAL-MANUSCRIPT-COVERAGE-20261211.md).

| Printed statement | Status | Correspondence |
|---|---|---|
| Main Theorem A (two block locality statements; Proposition 2.7 and Theorem 2.8). | COVERED / PUBLIC | `GraphRationalityInduced.universallyRational_iff_induced_blocks`; `GraphLocalityTheorems.heterogeneous_retention_iff_induced`; `GraphLocalityTheorems.kappa_eq_min_induced_blocks` |
| Main Theorem B (rational optimization and its boundary; Theorems 3.4–3.5 and Proposition 3.6). | COVERED / PUBLIC | `GraphChordalRationality.chordal_four_conditions`; `GraphHouse.phi_integer_witness`; cierre algorítmico de Teorema 3.4 descrito abajo |
| Main Theorem C (exact local laws and finite thresholds; Theorems 4.6–4.7 and Propositions 4.8 and 5.1). | COVERED / PUBLIC | `GraphC4.kappa_square_two`; `C4PoweredCurve.kappa_square_eq_two_div_max`; `C4CurveTheorem.*`; `GraphPentagon.kappa_cycleGraph_five`; `GraphK2m.kappa_completeBipartite_fin_two`; `GraphFullThreshold.threshold_finite_iff` |
| Lemma 2.1 (allocation moments). | COVERED / PUBLIC | `lean/AllocationPrinciple.lean`: `endpoint_indicator_moment`; `lean/AllocationMatchingMoments.lean`: `graph_matching_endpoint_moment` |
| Theorem 2.2 (categorical composition). | COVERED / PUBLIC | `lean/UnifiedPSD/MatchingGenerating.lean`: `glueFinitePoissonLaw`, `gluedState_matching`; `lean/GraphPoissonAllocation.lean`: `poissonAdmissible_allocate` |
| Corollary 2.3 (homogeneous composition). | COVERED / PUBLIC | `lean/MatchingHomogeneous.lean`: `allocatedPoissonLaw_homogeneous`; `lean/GraphHomogeneousAllocation.lean`: `homogeneousAdmissible_allocate` |
| Example 2.4 (the admissible marginal set need not be convex). | COVERED / PUBLIC | `lean/GraphC4Nonconvex.lean`: `first_perfect_admissible`, `second_perfect_admissible`, `mixture_identity`, `mixture_not_admissible`, `poissonAdmissible_not_convex` |
| Lemma 2.5 (closure, thinning, and attained retention). | COVERED / PUBLIC | `GraphPoissonTopology.isCompact_poissonAdmissible`; `GraphPoissonThinning.poissonAdmissible_downward`; `EdgeLawTransport.restrictGraphLaw`; `GraphPoweredRetention.powered_retentionFactors_eq_Icc`, `edgeless_kappa_eq_one` |
| Lemma 2.6 (PSD splitting and the heterogeneous exponent adapter). | COVERED / PUBLIC | `lean/GraphBlockExtraction.lean`: `exists_block_psd_decomposition`, `exists_block_adapter`; bases `GraphPSDDecomposition`, `GraphNormalization`, `AllocationPrinciple.heterogeneous_rpow_budget` |
| Proposition 2.7 (locality of universal rationality). | COVERED / PUBLIC | `lean/GraphRationalityInduced.lean`: `universallyRational_iff_induced_blocks` |
| Theorem 2.8 (exact blockwise retention region). | COVERED / PUBLIC | `lean/GraphLocalityTheorems.lean`: `heterogeneous_retention_iff_induced` |
| Corollary 2.9 (exact locality of the uniform constant). | COVERED / PUBLIC | `GraphLocalityTheorems.kappa_eq_min_induced_blocks`; `GraphBlockLocality.kappa_eq_one_of_no_blocks` |
| Lemma 3.1 (two-coordinate support). | COVERED / PUBLIC | `lean/DiagonalCouplingMaximum.lean`: `exists_two_coordinate_matrix_maximum` |
| Proposition 3.2 (rational book oracle and reconstruction). | COVERED / PUBLIC | `BookRealOracle.real_book_formula`; `BookRationalOracle.rational_graph_maximum`; `BookOracleEvaluation.support_eq_oracle`, `pairValue_eq_oracle`; auditorías `BookPairMachineAudit`, `BookPairGraphMachineAudit`, `BookPairInputMachineAudit`; `BinaryBookPadded.run_computes`, `run_realized` (modelo `Turing.TM2` de Mathlib mediante `PolyComputes` de openai/math) |
| Proposition 3.3 (affine elliptope hull and semidefinite lift). | COVERED / PUBLIC | `lean/BookElliptopeHull.lean`: `convexImage_eq_elliptope_hull`, `number_of_pairs`; `lean/BookSemidefiniteLift.lean`: `convexImage_iff_lift`, `scalar_variable_count`, `scalar_variable_quadratic_bound` |
| Theorem 3.4 (exact rational optimization by blocks). | COVERED / PUBLIC | `ConcreteGraphOptimizer.optimize_correct`; `BinaryGraphOptimizer.run_computes`, `run_tm2`, `run_correct`, `recognize_correct`, `checked_computes`, `checked_correct` |
| Theorem 3.5 (universal rationality on chordal graphs). | COVERED / PUBLIC | `lean/GraphChordalRationality.lean`: `chordal_four_conditions`, `ternary_irrational_of_not_bookBlocks` |
| Proposition 3.6 (irrationality of the house). | COVERED / PUBLIC | `GraphHouse.phi_integer_witness`, `not_universallyRational`; `HouseForbiddenObstructions.house_noK4`, `house_noGem`, `house_not_chordal`, `forbidden_exclusions_do_not_imply_rationality` |
| Proposition 4.1 (exact book constants). | COVERED / PUBLIC | `GraphBookRetention.kappa_book`, `kappa_book_no_leaves`, `kappa_K2` |
| Lemma 4.2 (the weighted compatibility inequality). | COVERED / PUBLIC | `lean/GraphPairCapacity.lean`: `graph_weighted_compatibility_bound` |
| Theorem 4.3 (exact pair-capacity criterion). | COVERED / PUBLIC | `lean/GraphPairCapacity.lean`: `graph_poisson_iff_pair_capacities` |
| Corollary 4.4 (rational laws and homogeneous bounds). | COVERED / PUBLIC | `RationalPairLaws.graph_exists_rational_law`; `RankTwoHomogeneous.graph_homogeneous_bounds`; construcción posterior `RationalComputedPairLaws.computed_pair_law` |
| Corollary 4.5 (the four-cycle capacity criterion). | COVERED / PUBLIC | `GraphC4.poisson_iff_seven`; `PoissonRankTwo.c4_poisson_iff_capacity` |
| Theorem 4.6 (sharp retention on the square). | COVERED / PUBLIC | `GraphC4.kappa_square_two`; `GraphMatchingPolytopeBridge.square_powered_hull`, `square_convexified_retention`; `C4Gram.c4_sharp_gram_witness` |
| Theorem 4.7 (the exact powered retention curve of the square). | COVERED / PUBLIC | `C4PoweredCurve.kappa_square_eq_two_div_max`, `continuousOn_kappa_square`; `C4EtaCurve.kappa_square_eq_min_eta`; `C4StrictCurve.kappa_strict_mono_below_full`; `C4ThresholdContact.exists_unique_threshold_solution`; `C4CurveTheorem.unique_maximizer_below_full`, `maximizers_at_threshold`, `unique_zero_maximizer_above_threshold`; `C4ThresholdEnclosure.exists_enclosed_square_threshold` |
| Proposition 4.8 (pentagon and width-two curves). | COVERED / PUBLIC | `GraphPentagon.kappa_cycleGraph_five`; `GraphK2m.kappa_completeBipartite_fin_two` |
| Corollary 4.9 (triangle-free blocks of matching number at most two). | COVERED / PUBLIC | `RankTwoBlockRetention.block_classification`, `kappa_blocks_matching_two` |
| Corollary 4.10 (Chernoff bound). | COVERED / PUBLIC | `lean/PoissonChernoff.lean`: `weighted_exponential_bound`, `upper_tail_chernoff`, `zero_mean_score` |
| Proposition 5.1 (finite threshold and exact locality). | COVERED / PUBLIC | `GraphFullThreshold.threshold_finite_iff`, `triangleFree_threshold_attained`, `triangleFree_threshold_bounds`; `GraphThresholdLocality.threshold_eq_max_induced_blocks` |
| Proposition 5.2 (local-minimum law and instance retention). | COVERED / PUBLIC | `LocalMinimumTheorem.localMinimumExactLaw`, `local_minimum_law_and_instance`; `LocalMinimumRetention.half_le_kappa_triangleFree`; `LocalMinimumAxiomAudit` |
| Corollary 5.3 (optimization and retention by blocks). | COVERED / PUBLIC | `GraphCommonBlockTheorem.rational_squared_optimizers`, `homogeneous_law_at_sharp_factors`, `sharp_product_region`, `heterogeneous_homogeneous_law`, `heterogeneous_homogeneous_region`, `homogeneous_product_region`; `RationalComputedSharpLaw.compute_correct` |
| Corollary 5.4 (complete-graph constants). | COVERED / PUBLIC | `GraphEvenClique.kappa_even`; `GraphOddClique.kappa_odd`; `GraphSmallCliques.kappa_K4`, `kappa_K5`; `GraphCliqueArithmetic.kappa_transcendental_iff` |
| Corollary 5.5 (clique-block graphs). | COVERED / PUBLIC | `GraphCliqueBlocks.kappa_eq_largest_clique`; `GraphCliqueArithmetic.clique_blocks_transcendental_iff`; `GraphPoweredRetention.edgeless_kappa_eq_one` |
| Conjecture 7.1. | OPEN | Son preguntas abiertas impresas. No se añaden axiomas ni endpoints que las den por demostradas. Sí se exige verificar los hechos auxiliares y las implicaciones condicionales que el texto afirma. |
| Proposition A.1 (exact gem optimum). | COVERED / PUBLIC | `GraphGemRationality.phi_integer_witness`, `not_universallyRational`; bases `GemGramUpper`, `GemRealization`, `GemRootMaximum.root_global_maximum` |
| Corollary A.2 (the positive-root scalar endpoint). | COVERED / PUBLIC | `GemPositiveRoot.gemP_existsUnique_nonneg_root`, `gemP_nonneg_root_bracket`, `gemP_nonneg_root_value_bracket`, `gemH_irrational_of_nonneg_root` |
| Proposition B.1 (certified threshold enclosure). | COVERED / PUBLIC | `C4ThresholdEnclosure.exists_enclosed_square_threshold` |
| Lemma C.1 (diagonal-coupling support). | COVERED / PUBLIC | `DiagonalCouplingMaximum.exists_two_coordinate_matrix_maximum` |
| Proposition C.2 (finite-branch identity). | COVERED / PUBLIC | `GraphHouseBranches.finite_branch_identity` |
