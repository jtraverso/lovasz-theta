# Independent semantic review — Preprint 1.0.1

Reviewed on December 12, 2026. This review concerns the printed mathematical assertions, their hypotheses, and the new proof details. Compilation, axiom checks, and public import tests have separate machine receipts. Declaration counts do not establish correspondence with the manuscript.

## Scope and baseline

The baseline is the completed formal-closure manuscript of December 11, preserved in `semantic-baseline/formal-closure-en.md` and its Spanish counterpart. Its full statement-to-Lean correspondence is preserved in `semantic-baseline/FINAL-MANUSCRIPT-COVERAGE-20261211.md`. The earlier public Preprint 1.0 is a separate historical edition with partial formal coverage.

The 1.0.1 manuscript preserves all 39 numbered or named statement bodies of the completed baseline, up to whitespace: 38 proved entries and Conjecture 7.1. The 38 entries include three introductory summaries and one numbered example; they are not 38 independent new theorems. The historical map also covers the unnumbered examples, tables, conditional structural facts, and the appendices. `build_coverage_inventory.py` repeats the exact comparison and selects correspondence rows by both statement kind and number, so Proposition 2.7 cannot be confused with equation (2.7).

The compatibility gate compares the types, declaration kinds, and axiom sets of the 606 baseline interfaces. It preserves all 606 and adds 19 optimization interfaces (16 theorems and three definitions). Their public visibility is established separately by the manuscript import client.

## 1. Masked book weights and signed objectives

For a selected vertex set S in a book B, the identity Phi_(B[S])(w) = Phi_B(w^S) follows in both directions. A selected correlation matrix extends by independent unit vectors; a full-book matrix restricts to S. Every retained objective term has the same coefficient and squared entry, and every other coefficient is zero. Neither direction uses nonnegative objective weights. An optimizer therefore transports with its rational squared coordinates and its real feasibility witness.

The concrete source path is `BookPaddedWeights` (the literal membership-mask coefficients), `BookPaddedOptimizer.solve_correct`, `BookPaddedOptimizer.value_eq_selectedValue`, and `ConcreteGraphOptimizer.localOutput_correct`. These declarations operate on the actual selected induced graph. They do not assume an unimplemented local optimization oracle.

## 2. Candidate count and global denominator

For a book with ell leaves and e = 2 ell + 1 edges, the auxiliary count is C = 4(1 + ell + choose(ell,2)). `BookValueScale.candidateBudget_double` proves 2C = e^2 + 7, including ell = 0. `GraphBlockEdgeBudget.book_edges_card` relates the leaf count to the actual induced block edge set. `BookValueScale.hub_candidate_union_card` bounds the union of the two auxiliary hub-parent tables, without doubling a value merely because it appears in both tables.

The auxiliary parent is used to count possible values. It does not alter the rooted schedule of the dynamic program. The original weights, not descendant charges, determine the book constants. Charges are added only after the local value has been computed. `BookValueScale.value_mem_constants` and `ConcreteGraphScale.localValue_scaled` supply that connection.

`ConcreteGraphScale.candidateBudget` is the input-edge count plus the sum of auxiliary book counts. Triangle-free blocks contribute zero additional book constants. Canonical block edge sets partition the graph edges, as used by `computed_edge_budget`. Thus `candidateBudget_double_le` proves 2T <= m^2 + 9m on the recognized graph class. `candidateBudget_bounded_books` proves T <= m + 4km when every book has at most k edges. These are graph-level estimates, including graphs with isolated vertices and the empty edge set.

`ConcreteGraphScale.denominator_candidate_budget` and `denominator_budget_sharp` construct the positive product of the reduced denominators of the finite constant set and prove

    0 < D <= 2^(64(L+1)T) <= 2^(32(L+1)(m^2+9m)).

`ConcreteGraphExecutionScale.trace_uniform_denominator_sharp` transfers divisibility and binary-length bounds to the concrete execution trace. `optimize_value_denominator_sharp` applies them to the returned value. No unproved estimate about a hypothetical trace is substituted for the actual optimizer.

## 3. Origin of the constant 64

The new sentence in Theorem 3.4 points to `UnifiedPSD.BookValueScale.value_bits`. This endpoint bounds the actual book value, including a selected induced subgraph, by BitsBound(64(L+1)). It follows through `output_value_bits` from `PairRationalOracle.pairOracle_bits`.

In the latter proof, differences of input coefficients have bound 2L+1. The triangle oracle supplies a fixed linear bit bound in this parameter, and the final additions, subtractions, and division by two stay within 64(L+1). `RationalOracleBounds.triangleOracle_bits` and the rational arithmetic lemmas verify those operations. The number 64 is a conservative explicit bound for those fixed rational formulas. The paper does not claim that it is the optimal constant.

## 4. State magnitudes and binary computation

`ConcreteGraphStateHeight.actual_states_messages` supplies the semantics-based magnitude control for states and messages. The zero squared-edge vector is feasible for either boundary state, so the nonnegative state-value bound does not require nonnegative input weights. Absolute input weights control the objective because every squared correlation entry lies in [0,1]. This justifies the manuscript's W, Delta, and modified-weight estimates.

The sharper denominator estimate is additional to the existing numerator, modified-weight, and output-coordinate bounds. It does not replace the previously proved conservative height bound inside the binary running-time argument. The release makes no runtime speedup claim from the denominator improvement alone.

`ConcreteGraphOptimizer.optimize_correct` returns rational squared coordinates with a feasible block assignment and proves realization and optimality. `BinaryGraphOptimizer.run_computes`, `run_tm2`, `run_correct`, `recognize_correct`, `checked_computes`, and `checked_correct` instantiate the local routines and recognition in the binary Turing-machine construction. The actual execution need not construct a real PSD matrix. The correctness theorem supplies that matrix mathematically. The separate compact-law extraction is computable; its running time is not bounded in the manuscript or companion.

## 5. Appendix D.1 and one simultaneous law

The direct doubled-flow argument agrees with `PairCapacityCuts.pair_capacities_iff_cutTests` and `PairPackingDual.pair_capacity_duality`. The compatibility relation is symmetric and irreflexive, the edge marginals are nonnegative, and the capacities are 2 z_e z_f on compatible pairs. The attained duality is proved for the finite pair-packing problem before the normalization threshold is imposed.

`PairDualBinary.dual_at_binary` identifies the binary slack. `bipartite_iff_binary` and `pentagon_iff_binary_and_mass` prove the corresponding finite test criteria. For the pentagon, A != B leaves a proper induced compatibility subgraph and hence permits the two-color rounding; A = B is handled by the total-mass bound m <= 2. The resulting pair masses feed the finite-law construction and all Poisson tests for one law. No separate law is chosen for each test.

## 6. Poisson dependency and arithmetic classification

The independent review in `dependencies/DEPENDENCY-AUDIT.md` identifies the already public Poisson v1.0 release, its immutable commit, public PDF, and successful distribution verification. The manuscript now cites that public version.

For Corollaries 5.4 and 5.5, the relevant general contact and transcendence proof is present in this Paper IV source. `GeneralMassContact.exists_stationary_contact` constructs a contact for the actual optimum, and `theta_transcendental` covers every rank at least three. The graph-level endpoints give the stated even/odd constants and clique-block arithmetic classification. General uniqueness of the contact is not an extra premise.

## Review conclusion

The statement bodies and their baseline semantic correspondence are preserved. The new denominator estimates connect the concrete book values, actual block edge counts, execution trace, and returned optimizer value. The masked-weight explanation, the origin of 64, and Appendix D.1 agree with their formal endpoints. The public-reference correction affects bibliography and metadata, not mathematical assumptions.

Conjecture 7.1 and the explicitly identified questions in Section 7 remain part of the research agenda; they are cataloged as open assertions rather than proved results. All proved manuscript interfaces must pass the separate public-import gate before this package receives its final release-gate status.
