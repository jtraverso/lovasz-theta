import GraphTriangleFreeOracle

/-! Exact equivalence of finite matching states and Mathlib subgraph
matchings. Extracted without changing declarations or proofs from
GraphMatchingPolytopeBridge to keep the canonical-state interface independent
of the square analysis. -/

open scoped BigOperators
namespace UnifiedPSD.GraphMatchingPolytopeBridge
open GraphPairCapacity GraphPoweredRetention

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def incidence (s : MatchingState G) : G.edgeSet → ℝ :=
  fun e => if e ∈ s.val then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem matching_iff_cut_card (S : Finset G.edgeSet) : IsMatching G S ↔
    ∀ v, (MatchingPolytope.Multi.gcut (MatchingPolytope.edgeEnds G) S {v}).card ≤ 1 := by
  have hmem (v : V) (e : G.edgeSet) :
      e ∈ MatchingPolytope.Multi.gcut (MatchingPolytope.edgeEnds G) S {v} ↔
        e ∈ S ∧ v ∈ e.val.toFinset := by
    rw [MatchingPolytope.Multi.mem_gcut_singleton_of_nodiag
      (fun f _ => G.not_isDiag_of_mem_edgeSet f.property)]
    simp [MatchingPolytope.edgeEnds]
  constructor
  · intro h v
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hef
    obtain ⟨heS, hev⟩ := (hmem v e).mp he
    obtain ⟨hfS, hfv⟩ := (hmem v f).mp hf
    exact (Finset.disjoint_left.mp (h heS hfS hef)) hev hfv
  · intro h e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hev hfv
    exact hef (Finset.card_le_one.mp (h v) e ((hmem v e).mpr ⟨he, hev⟩)
      f ((hmem v f).mpr ⟨hf, hfv⟩))

omit [Fintype V] [DecidableRel G.Adj] in
theorem incidence_mem_matchingVectors (s : MatchingState G) :
    incidence G s ∈ MatchingPolytope.matchingVectors G := by
  have he : incidence G s = MatchingPolytope.Multi.chi s.val := by
    funext e
    by_cases h : e ∈ s.val <;> simp [incidence, MatchingPolytope.Multi.chi, h]
  rw [he]
  exact MatchingPolytope.chi_mem_matchingVectors G ((matching_iff_cut_card G s.val).mp s.property)

theorem matchingVectors_eq_range : MatchingPolytope.matchingVectors G = Set.range (incidence G) := by
  classical
  ext x
  constructor
  · rintro ⟨M, hM, rfl⟩
    let S := MatchingPolytope.edgesOf G M
    have hS : IsMatching G S := (matching_iff_cut_card G S).mpr
      (MatchingPolytope.card_gcut_edgesOf_le G hM)
    refine ⟨⟨S, hS⟩, ?_⟩
    funext e
    change (if e ∈ MatchingPolytope.edgesOf G M then 1 else 0) =
      (if e.val ∈ M.edgeSet then 1 else 0)
    simp only [MatchingPolytope.mem_edgesOf G]
  · rintro ⟨s, rfl⟩
    exact incidence_mem_matchingVectors G s

theorem matchingPolytope_eq_state_hull :
    MatchingPolytope.matchingPolytope G = convexHull ℝ (Set.range (incidence G)) := by
  rw [← matchingVectors_eq_range, MatchingPolytope.edmonds_matching_polytope]

theorem triangleFree_powered_hull (hG : G.CliqueFree 3) (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (poweredImage G r) = convexHull ℝ (Set.range (incidence G)) := by
  rw [GraphTriangleFreeOracle.powered_convexHull_eq_matchingPolytope G hG r hr,
    matchingPolytope_eq_state_hull]

end
end UnifiedPSD.GraphMatchingPolytopeBridge
