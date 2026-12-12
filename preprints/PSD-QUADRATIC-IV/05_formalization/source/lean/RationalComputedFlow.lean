import RationalOddSeparation
import MaterializedScalingFlow
import LeanPool.MaxFlowMinCut
import Mathlib.Data.Finset.Sort

/-! # An executable rational maximum flow

The program clears a computed common denominator, runs the checked binary
capacity-scaling algorithm with materialized states, and divides the integer flow back. Finite
ordered node types are enumerated using the computable order isomorphism.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedFlow

open Contrib.MaxFlowMinCut

section Finite
variable {n : ℕ}

def flow (c : Fin n → Fin n → ℚ) (a z : Fin n) : Fin n → Fin n → ℚ :=
  let C := MaterializedScalingFlow.freeze (RationalOddSeparation.capacity c)
  let b := MaterializedScalingFlow.matrix (MaterializedScalingFlow.maxFlow C a z).1
  let D := RationalOddSeparation.denominator c
  fun i j => (b i j : ℚ) / D

theorem flow_eq (c : Fin n → Fin n → ℚ) (a z : Fin n) :
    flow c a z = fun i j =>
      (BinaryCapacityScaling.maxFlow (RationalOddSeparation.capacity c) a z i j : ℚ) /
        RationalOddSeparation.denominator c := by
  simp only [flow, MaterializedScalingFlow.maxFlow_matrix,
    MaterializedScalingFlow.matrix_freeze]

theorem flow_realizes (Net : Network (Fin n)) (c : Fin n → Fin n → ℚ)
    (hcap : ∀ i j, Net.cap i j = (c i j : ℝ)) :
    ∃ P : Flow Net,
      (∀ i j, P.f i j = (flow c Net.s Net.t i j : ℝ)) ∧
      ∀ P' : Flow Net, P'.value ≤ P.value := by
  let D := RationalOddSeparation.denominator c
  let C := RationalOddSeparation.capacity c
  let b := BinaryCapacityScaling.maxFlow C Net.s Net.t
  have hD : (0 : ℚ) < D := Nat.cast_pos.mpr (RationalOddSeparation.denominator_pos c)
  have hc : ∀ i j, 0 ≤ c i j := by
    intro i j
    have h : (0 : ℝ) ≤ (c i j : ℝ) := (hcap i j) ▸ Net.capNonneg i j
    exact_mod_cast h
  obtain ⟨hb, _⟩ := BinaryCapacityScaling.maxFlow_correct C Net.s Net.t Net.st
  have hflow : ∀ i j, flow c Net.s Net.t i j = (b i j : ℚ) / D := by
    intro i j
    exact congrFun (congrFun (flow_eq c Net.s Net.t) i) j
  have hfeas : ∀ i j, flow c Net.s Net.t i j ≤ c i j := by
    intro i j
    rw [hflow]
    apply (div_le_iff₀ hD).mpr
    have hh : (b i j : ℚ) ≤ (C i j : ℚ) := by exact_mod_cast hb.capacity i j
    have he : (C i j : ℚ) = D * c i j := RationalOddSeparation.capacity_eq c hc i j
    rw [he] at hh
    simpa only [mul_comm] using hh
  let P : Flow Net := {
    f := fun i j => (flow c Net.s Net.t i j : ℝ)
    skew := by
      intro i j
      simp only [hflow]
      have hs : b i j = -b j i := hb.antisymm i j
      rw [hs]
      push_cast
      ring
    capacitated := by
      intro i j
      rw [hcap]
      exact_mod_cast hfeas i j
    conserved := by
      intro i his hit
      have he : (∑ j, flow c Net.s Net.t i j) = 0 := by
        simp only [hflow, ← Finset.sum_div, ← Int.cast_sum]
        rw [show (∑ j, b i j) = 0 from hb.conservation i his hit]
        simp
      exact_mod_cast he }
  let S := BinaryCapacityScaling.minCut C Net.s Net.t
  obtain ⟨hs, ht, hval, _⟩ := BinaryCapacityScaling.minCut_correct C Net.s Net.t Net.st
  let cut : Cut Net := ⟨S, hs, ht⟩
  have hv : (∑ j, flow c Net.s Net.t Net.s j) =
      RationalOddSeparation.cutValue c S := by
    simp only [hflow, ← Finset.sum_div, ← Int.cast_sum]
    apply (div_eq_iff (ne_of_gt hD)).mpr
    calc
      ((∑ j, b Net.s j : ℤ) : ℚ) =
          (OAI.BinaryMatching.UnitFlow.cutCapacity C S : ℚ) := by exact_mod_cast hval.symm
      _ = D * RationalOddSeparation.cutValue c S := RationalOddSeparation.scaled_cutValue c hc S
      _ = _ := mul_comm _ _
  have heq : P.value = cut.capacity := by
    simp only [Flow.value, P, Cut.capacity, cut]
    simp_rw [hcap]
    have hv' : (∑ j, (flow c Net.s Net.t Net.s j : ℝ)) =
        ((RationalOddSeparation.cutValue c S : ℚ) : ℝ) := by exact_mod_cast hv
    rw [hv']
    simp only [RationalOddSeparation.cutValue, Rat.cast_sum]
    rfl
  exact ⟨P, fun _ _ => rfl, fun P' => (value_le_capacity P' cut).trans_eq heq.symm⟩

end Finite

end UnifiedPSD.RationalComputedFlow
