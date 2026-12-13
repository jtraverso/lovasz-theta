import GraphBlockEdgePartition
import RationalPairLaws
import RankTwoHomogeneous

/-! # A polynomial-size common sample table for block laws

Only empty, singleton and ordered-pair samples are stored locally. A tagged
union makes these different local sample spaces available to the categorical
composition theorem without enumerating the global matching space.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalCompactSamples

open GraphBlockGraphs GraphBlockEdgePartition GraphPairCapacity
  GeneralPairCapacity PoissonRankTwo EdgeLawTransport RationalPairLaws

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev LocalSample (B : BlockIndex G) :=
  Option ((blockGraph G B.val).edgeSet ⊕
    ((blockGraph G B.val).edgeSet × (blockGraph G B.val).edgeSet))

abbrev SharedSample := Σ B : BlockIndex G, LocalSample G B

def sampleState (s : SharedSample G) : Finset G.edgeSet :=
  (pairState (EdgeCompatible (blockGraph G s.1.val)) s.2).map (blockEdgeToGlobal G s.1)

omit [DecidableRel G.Adj] in
theorem sampleState_matching (s : SharedSample G) : IsMatching G (sampleState G s) := by
  intro e he e' he' hne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he'
  exact pairState_pairwise (EdgeCompatible (blockGraph G s.1.val))
    (fun _ _ h => edgeCompatible_symm _ h) s.2 hi hj
    (fun h => hne (congrArg (blockEdgeToGlobal G s.1) h))

omit [DecidableRel G.Adj] in
theorem sampleState_card_le_two (s : SharedSample G) : (sampleState G s).card ≤ 2 := by
  rcases s with ⟨B, s⟩
  change ((pairState (EdgeCompatible (blockGraph G B.val)) s).map
    (blockEdgeToGlobal G B)).card ≤ 2
  rw [Finset.card_map]
  cases s with
  | none => simp [pairState]
  | some s =>
    cases s with
    | inl e => simp [pairState]
    | inr ef =>
      dsimp [pairState]
      split
      · by_cases h : ef.1 = ef.2 <;> simp [h]
      · simp

set_option maxHeartbeats 1000000 in
def liftLocalLaw (B : BlockIndex G) (z : (blockGraph G B.val).edgeSet → ℝ)
    (law : FinitePoissonLaw (pairState (EdgeCompatible (blockGraph G B.val))) z) :
    FinitePoissonLaw (sampleState G) (extendByZero (blockEdgeToGlobal G B) z) := by
  let f : LocalSample G B → SharedSample G := fun s => ⟨B, s⟩
  let states : LocalSample G B → Finset G.edgeSet := fun s =>
    (pairState (EdgeCompatible (blockGraph G B.val)) s).map (blockEdgeToGlobal G B)
  have hstate : ∀ s, sampleState G (f s) = states s := fun _ => rfl
  let mapped : FinitePoissonLaw states (extendByZero (blockEdgeToGlobal G B) z) :=
    mapLaw (blockEdgeToGlobal G B) _ z law
  exact pushforwardLaw states (sampleState G) f hstate _ mapped

theorem liftLocalLaw_rational (B : BlockIndex G) (z : (blockGraph G B.val).edgeSet → ℝ)
    (law : FinitePoissonLaw (pairState (EdgeCompatible (blockGraph G B.val))) z)
    (hq : ∀ s, ∃ q : ℚ, law.weight s = (q : ℝ)) (s : SharedSample G) :
    ∃ q : ℚ, (liftLocalLaw G B z law).weight s = (q : ℝ) := by
  change ∃ q : ℚ, pushforwardWeight (fun t : LocalSample G B => (⟨B, t⟩ : SharedSample G))
    law.weight s = (q : ℝ)
  exact rational_pushforwardWeight (fun t : LocalSample G B => (⟨B, t⟩ : SharedSample G))
    law.weight hq s

theorem localSample_card (B : BlockIndex G) :
    Fintype.card (LocalSample G B) =
      1 + Fintype.card (blockGraph G B.val).edgeSet +
        (Fintype.card (blockGraph G B.val).edgeSet) ^ 2 := by
  simp [LocalSample, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, pow_two]
  omega

theorem sum_local_edge_card :
    (∑ B : BlockIndex G, Fintype.card (blockGraph G B.val).edgeSet) =
      Fintype.card G.edgeSet := by
  have h := sum_block_edges G (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using h

theorem sharedSample_card : Fintype.card (SharedSample G) =
    Fintype.card (BlockIndex G) + Fintype.card G.edgeSet +
      ∑ B : BlockIndex G, (Fintype.card (blockGraph G B.val).edgeSet) ^ 2 := by
  rw [Fintype.card_sigma]
  simp_rw [localSample_card, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [sum_local_edge_card G]

/-- The common table has at most m²+2m entries, where m is the number of
actual graph edges. It has no entry for a general global matching. -/
theorem sharedSample_card_le :
    Fintype.card (SharedSample G) ≤
      (Fintype.card G.edgeSet) ^ 2 + 2 * Fintype.card G.edgeSet := by
  have hsq : (∑ B : BlockIndex G,
      (Fintype.card (blockGraph G B.val).edgeSet) ^ 2) ≤
      (Fintype.card G.edgeSet) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (BlockIndex G)))
      (f := fun B => Fintype.card (blockGraph G B.val).edgeSet)
      (fun _ _ => Nat.zero_le _)
    simpa only [sum_local_edge_card G] using h
  rw [sharedSample_card]
  have hB := blocks_card_le_edges G
  omega

/-- Indices of the two rational tables: categorical probabilities and local
sample masses. Graph incidences and deterministic retention rules are fixed. -/
abbrev ParameterIndex :=
  (V × Option (BlockIndex G)) ⊕ (BlockIndex G × SharedSample G)

theorem parameterIndex_card_le :
    Fintype.card (ParameterIndex G) ≤
      Fintype.card V * (Fintype.card G.edgeSet + 1) +
        Fintype.card G.edgeSet *
          ((Fintype.card G.edgeSet) ^ 2 + 2 * Fintype.card G.edgeSet) := by
  simp only [ParameterIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  apply add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (blocks_card_le_edges G) 1)
  · exact Nat.mul_le_mul (blocks_card_le_edges G) (sharedSample_card_le G)

end

end UnifiedPSD.RationalCompactSamples
