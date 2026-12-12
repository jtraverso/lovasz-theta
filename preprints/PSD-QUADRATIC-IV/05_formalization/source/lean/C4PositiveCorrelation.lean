import GraphC4

/-! The positive-correlation example preceding Corollary 2.3, with the
same explicit law on actual square matchings. -/

open scoped BigOperators
namespace UnifiedPSD.C4PositiveCorrelation

open PoissonRankTwo GraphC4 GraphPairCapacity EdgeLawTransport

noncomputable section

def halfLaw : FinitePoissonLaw c4State (fun _ => (1 / 2 : ℝ)) :=
  c4LawOfPairMasses _ (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem halfLaw_weight (ω : Fin 7) :
    halfLaw.weight ω = if ω = 5 ∨ ω = 6 then 1 / 2 else 0 := by
  fin_cases ω <;> norm_num [halfLaw, c4LawOfPairMasses, c4Weight]

def graphLaw : FinitePoissonLaw (fun ω : Fin 7 => (stateFromSeven ω).val)
    (fun _ : square.edgeSet => (1 / 2 : ℝ)) where
  weight := halfLaw.weight
  nonneg := halfLaw.nonneg
  normalized := halfLaw.normalized
  marginal := by
    intro e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    simpa only [stateFromSeven, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.apply_eq_iff_eq, exists_eq_right] using halfLaw.marginal i
  poisson := by
    intro a ha
    change (∑ ω : Fin 7, halfLaw.weight ω *
      ∏ e ∈ (c4State ω).map edgeEquiv.toEmbedding, (1 + a e)) ≤ _
    simp only [Finset.prod_map]
    rw [← edgeEquiv.sum_comp]
    exact halfLaw.poisson (fun i => a (edgeEquiv i)) (fun i => ha (edgeEquiv i))

theorem graphLaw_weight (ω : Fin 7) :
    graphLaw.weight ω = if ω = 5 ∨ ω = 6 then 1 / 2 else 0 := by
  exact halfLaw_weight ω

/-- Marginals and the product bound hold for the actual graph's matching
states; the only positive masses are its two perfect matchings. -/
theorem uniform_two_perfect_poisson :
    ∃ law : FinitePoissonLaw (fun ω : Fin 7 => (stateFromSeven ω).val)
      (fun _ : square.edgeSet => (1 / 2 : ℝ)),
      ∀ ω, law.weight ω = if ω = 5 ∨ ω = 6 then 1 / 2 else 0 :=
  ⟨graphLaw, graphLaw_weight⟩

/-- The mass of an opposite pair is 1/2, strictly larger than the product
1/4 of its two marginals. -/
theorem opposite_joint_and_product :
    (∑ ω : Fin 7, if edgeLabel 0 ∈ (stateFromSeven ω).val ∧
        edgeLabel 2 ∈ (stateFromSeven ω).val then graphLaw.weight ω else 0) = 1 / 2 ∧
      (1 / 2 : ℝ) * (1 / 2) = 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by
  constructor
  · have hm (i : Fin 4) (ω : Fin 7) :
        edgeLabel i ∈ (stateFromSeven ω).val ↔ i ∈ c4State ω := by
      change edgeEquiv.toEmbedding i ∈ (c4State ω).map edgeEquiv.toEmbedding ↔ _
      simp
    simp only [hm, graphLaw_weight, Fin.sum_univ_succ]
    norm_num [c4State]
  · norm_num

end
end UnifiedPSD.C4PositiveCorrelation
