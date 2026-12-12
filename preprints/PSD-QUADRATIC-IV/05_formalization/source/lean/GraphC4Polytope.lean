import GraphC4
import Mathlib.Analysis.Convex.Hull

/-! # Sharp square retention on the canonical matching polytope -/

open scoped BigOperators

namespace UnifiedPSD.GraphC4Polytope

open GraphC4 GraphPairCapacity GraphRetention GraphPoweredRetention
open PoissonRankTwo C4Gram

noncomputable section

def incidence (s : MatchingState square) : square.edgeSet → ℝ :=
  fun e => if e ∈ s.val then 1 else 0

def matchingPolytope : Set (square.edgeSet → ℝ) :=
  convexHull ℝ (Set.range incidence)

theorem polytope_nonneg (x : square.edgeSet → ℝ) (hx : x ∈ matchingPolytope)
    (e : square.edgeSet) : 0 ≤ x e := by
  have hsubset : matchingPolytope ⊆ {z | 0 ≤ z e} := by
    apply convexHull_min
    · rintro _ ⟨s, rfl⟩
      simp only [Set.mem_ofPred_eq, incidence]
      split <;> norm_num
    · intro u hu v hv a b ha hb _
      exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  exact hsubset hx

theorem polytope_adjacent_budget (x : square.edgeSet → ℝ) (hx : x ∈ matchingPolytope)
    (i : Fin 4) : x (edgeLabel i) + x (edgeLabel (i + 1)) ≤ 1 := by
  have hne : edgeLabel i ≠ edgeLabel (i + 1) := by
    intro h
    have hi := edgeLabel_injective h
    fin_cases i <;> norm_num at hi
  have hconflict : ¬ EdgeCompatible square (edgeLabel i) (edgeLabel (i + 1)) := by
    fin_cases i <;> decide
  have hsubset : matchingPolytope ⊆ {z | z (edgeLabel i) + z (edgeLabel (i + 1)) ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨s, rfl⟩
      change incidence s (edgeLabel i) + incidence s (edgeLabel (i + 1)) ≤ 1
      by_cases hi : edgeLabel i ∈ s.val
      · have hj : edgeLabel (i + 1) ∉ s.val := fun hj =>
          hconflict (s.property hi hj hne)
        simp [incidence, hi, hj]
      · unfold incidence
        rw [ite_eq_right hi]
        split <;> norm_num
    · intro u hu v hv a b ha hb hab
      change (a * u _ + b * v _) + (a * u _ + b * v _) ≤ 1
      have h₁ := mul_le_mul_of_nonneg_left hu ha
      have h₂ := mul_le_mul_of_nonneg_left hv hb
      nlinarith
  exact hsubset hx

/-- Every point of the matching polytope has the claimed retained law. -/
theorem polytope_seven_eighths (x : square.edgeSet → ℝ) (hx : x ∈ matchingPolytope) :
    PoissonAdmissible square (fun e => (7 / 8) * x e) := by
  let z : Fin 4 → ℝ := fun i => x (edgeLabel i)
  have hz : ∀ i, 0 ≤ z i := fun i => polytope_nonneg x hx _
  have h₀ := polytope_adjacent_budget x hx 0
  have h₁ := polytope_adjacent_budget x hx 1
  have h₂ := polytope_adjacent_budget x hx 2
  have h₃ := polytope_adjacent_budget x hx 3
  have hlaw := c4_budget_seven_eighths_poisson z hz h₀ h₁ h₂ h₃
  have hp := (poisson_iff_seven (fun i => (7 / 8) * z i)).mpr hlaw
  have he : (fun e => (7 / 8) * z (edgeEquiv.symm e)) = fun e => (7 / 8) * x e := by
    funext e
    change (7 / 8) * x (edgeEquiv (edgeEquiv.symm e)) = _
    rw [Equiv.apply_symm_apply]
  rwa [he] at hp

def sharpPoint : square.edgeSet → ℝ :=
  (5 / 7 : ℝ) • incidence (stateFromSeven 5) +
    (2 / 7 : ℝ) • incidence (stateFromSeven 6)

theorem sharpPoint_mem : sharpPoint ∈ matchingPolytope := by
  apply (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (Set.mem_range_self (stateFromSeven 5)))
    (subset_convexHull ℝ _ (Set.mem_range_self (stateFromSeven 6)))
    (by norm_num) (by norm_num) (by norm_num)

theorem sharpPoint_value (i : Fin 4) :
    sharpPoint (edgeLabel i) = c4Alternating (5 / 7) (2 / 7) i := by
  change (5 / 7) * incidence (stateFromSeven 5) (edgeEquiv i) +
    (2 / 7) * incidence (stateFromSeven 6) (edgeEquiv i) = _
  simp only [incidence, stateFromSeven, Finset.mem_map, Equiv.toEmbedding_apply,
    Equiv.apply_eq_iff_eq, exists_eq_right]
  fin_cases i <;> norm_num [c4State, c4Alternating]

theorem no_polytope_factor_above_seven_eighths (t : ℝ) (ht : 7 / 8 < t) (ht₁ : t ≤ 1) :
    ¬ ∀ x ∈ matchingPolytope, PoissonAdmissible square (fun e => t * x e) := by
  intro h
  have hp := h sharpPoint sharpPoint_mem
  have he : (fun e => t * sharpPoint e) =
      fun e => c4Alternating ((5 / 7) * t) ((2 / 7) * t) (edgeEquiv.symm e) := by
    funext e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    rw [Equiv.symm_apply_apply]
    change t * sharpPoint (edgeLabel i) = _
    rw [sharpPoint_value]
    fin_cases i <;> simp [c4Alternating, mul_comm]
  rw [he] at hp
  exact c4_no_law_above_retention t ht ht₁ ((poisson_iff_seven _).mp hp)

/-- The matching-polytope part of Theorem 4.6. -/
theorem polytope_retentionConstant : retentionConstant square matchingPolytope = 7 / 8 := by
  apply le_antisymm
  · by_contra hn
    have hm := retentionConstant_mem square matchingPolytope
    exact no_polytope_factor_above_seven_eighths _ (lt_of_not_ge hn) hm.2.1 hm.2.2
  · exact le_retentionConstant_of_mem square matchingPolytope
      ⟨by norm_num, by norm_num, polytope_seven_eighths⟩

end

end UnifiedPSD.GraphC4Polytope
