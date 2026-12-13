import MatchingSelectedTransport
import GraphMatchingStateBridge

/-!
# Triangle-free selected PSD states reduce to modified-weight matching

The Paper II theorem is connected to the actual finite matching maximum
and to the selected support value of Paper IV.  Equation (3.10) consequently
has no matching-oracle premise: the equality follows from the graph's
triangle-freeness and the nonpositive allocation charges.
-/

open scoped BigOperators

namespace UnifiedPSD.TriangleFreeSelectedReduction

open GraphAllocation GraphPairCapacity GraphRationality GraphTriangleFreeOracle
  GraphMatchingPolytopeBridge MatchingStateReduction MatchingSelectedTransport
  GraphSelectedValue GraphBlockGraphs GraphReciprocal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem incidence_weightValue (w : G.edgeSet → ℝ) (M : MatchingState G) :
    PSDEdmonds.weightValue G w (incidence G M) = matchingValue G w M := by
  simp [PSDEdmonds.weightValue, incidence, matchingValue, mul_ite]

/-- The real signed PSD optimum is attained by one actual matching. -/
theorem phi_matching_optimizer (hG : G.CliqueFree 3) (w : G.edgeSet → ℝ) :
    ∃ M : MatchingState G, phi G w = matchingValue G w M ∧
      ∀ N : MatchingState G, matchingValue G w N ≤ matchingValue G w M := by
  obtain ⟨x, hx, hp, hm, hpsd⟩ := PSDEdmonds.exists_common_weighted_optimizer G
    (noTriangle_of_cliqueFree G hG) w
  rw [matchingVectors_eq_range G] at hx
  obtain ⟨M, rfl⟩ := hx
  rw [← rawImage_eq_paperII G] at hp
  obtain ⟨R, hR, hMR⟩ := hp
  have hval : objective G w R = matchingValue G w M := by
    change PSDEdmonds.weightValue G w (squaredVector G R) = _
    rw [← hMR, incidence_weightValue]
  refine ⟨M, ?_, ?_⟩
  · rw [← hval]
    apply phi_eq_of_maximizer G w R hR
    intro T hT
    have ht : squaredVector G T ∈ PSDEdmonds.psdSquareVectors G :=
      (rawImage_eq_paperII G) ▸ ⟨T, hT, rfl⟩
    have hh := hpsd (squaredVector G T) ht
    change objective G w T ≤ PSDEdmonds.weightValue G w (incidence G M) at hh
    rw [incidence_weightValue, ← hval] at hh
    exact hh
  · intro N
    have hh := hm (incidence G N) (incidence_mem_matchingVectors G N)
    simpa only [incidence_weightValue] using hh

theorem phi_eq_matchingOptimum (hG : G.CliqueFree 3) (w : G.edgeSet → ℝ) :
    phi G w = matchingOptimum G w Finset.univ := by
  obtain ⟨M, hval, hmax⟩ := phi_matching_optimizer G hG w
  rw [hval]
  apply le_antisymm
  · exact matchingValue_le_optimum G w Finset.univ M (Finset.subset_univ _)
  · apply Finset.sup'_le
    intro N _
    exact hmax N

/-- The selected value appearing in the allocation recurrence, on a fixed
ambient graph, equals its exact matching optimum whenever the selected
spanning graph is triangle-free. -/
theorem selectedValue_eq_matchingOptimum (w : G.edgeSet → ℝ) (S : Finset V)
    (hS : (blockGraph G S).CliqueFree 3) :
    selectedValue G w S = matchingOptimum G w S := by
  rw [selectedValue, phi_eq_matchingOptimum (blockGraph G S) hS]
  exact matchingOptimum_selected G w S

theorem selectedValue_attained_by_matching (w : G.edgeSet → ℝ) (S : Finset V)
    (hS : (blockGraph G S).CliqueFree 3) :
    ∃ M : MatchingState G, endpoints G M ⊆ S ∧
      selectedValue G w S = matchingValue G w M := by
  rw [selectedValue_eq_matchingOptimum G w S hS]
  exact matchingOptimum_attained G w S

/-- Literal PSD-valued version of equation (3.10). The selected parent is
retained even if the maximizing matching leaves it unmatched. -/
theorem selectedPSDOptimum_eq_modifiedMatching (hG : G.CliqueFree 3)
    (w : G.edgeSet → ℝ) (Δ : V → ℝ) (B : Finset V) (p : V)
    (hp : p ∈ B) (t : Bool) (hΔ : ∀ v ∈ B, Δ v ≤ 0) (hΔp : Δ p = 0) :
    (selectedSets B p t).sup' (selectedSets_nonempty B p hp t)
      (fun S => selectedValue G w S + ∑ v ∈ S ∩ B.erase p, Δ v) =
      matchingOptimum G (modifiedWeight G w Δ) (stateDomain B p t) := by
  rw [← selectedOptimum_eq_modifiedMatching G w Δ B p hp t hΔ hΔp]
  apply Finset.sup'_congr
  · rfl
  intro S hS
  rw [selectedValue_eq_matchingOptimum G w S
    (SimpleGraph.CliqueFree.anti (blockGraph_le G S) hG)]
  rw [← charge_eq_children Δ B S p ((mem_selectedSets B S p t).mp hS).1 hΔp]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem star_triangleFree (a : V) (hstar : ∀ u v, G.Adj u v → u = a ∨ v = a) :
    G.CliqueFree 3 := by
  classical
  intro T hT
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := G.is3Clique_iff.mp hT
  have h1 := hstar u v huv
  have h2 := hstar u w huw
  have h3 := hstar v w hvw
  rcases h1 with rfl | rfl
  · rcases h3 with hv | hw
    · exact huv.ne hv.symm
    · exact huw.ne hw.symm
  · rcases h2 with hu | hw
    · exact huv.ne hu
    · exact hvw.ne hw.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem matching_card_le_one_of_star (a : V)
    (hstar : ∀ u v, G.Adj u v → u = a ∨ v = a) (M : MatchingState G) :
    M.val.card ≤ 1 := by
  have hhub (e : G.edgeSet) : a ∈ e.val.toFinset := by
    have hadj : G.Adj (edgeLeft G e) (edgeRight G e) := by
      apply G.mem_edgeSet.mp
      rw [edge_rep]
      exact e.property
    rw [edge_toFinset]
    rcases hstar _ _ hadj with he | he <;> simp [he]
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hne
  exact (Finset.disjoint_left.mp (M.property he hf hne)) (hhub e) (hhub f)

/-- The selected star or independent graph has an optimizer using at most
one actual edge. This is the small-support branch of the book pruning rule. -/
theorem selected_star_optimizer (w : G.edgeSet → ℝ) (S : Finset V) (a : V)
    (hstar : ∀ u v, (blockGraph G S).Adj u v → u = a ∨ v = a) :
    ∃ M : MatchingState G, endpoints G M ⊆ S ∧ M.val.card ≤ 1 ∧
      selectedValue G w S = matchingValue G w M := by
  obtain ⟨M, he, _⟩ := phi_matching_optimizer (blockGraph G S)
    (star_triangleFree (blockGraph G S) a hstar) (selectedWeight G w S)
  refine ⟨promote G S M, promote_endpoints G S M, ?_, ?_⟩
  · change (M.val.map (EdgeLawTransport.subgraphEdgeEmbedding (blockGraph_le G S))).card ≤ 1
    rw [Finset.card_map]
    exact matching_card_le_one_of_star (blockGraph G S) a hstar M
  · rw [promote_value]
    exact he

end

end UnifiedPSD.TriangleFreeSelectedReduction
