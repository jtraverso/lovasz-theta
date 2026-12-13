import BaranyaiLib.IntegralFlow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field

/-! # Rational maximum flows

Clear a common denominator in a finite rational-capacity network, apply the
proved integral maximum-flow theorem, and divide the flow back. This is used
to obtain genuinely rational matching laws, including boundary faces.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalFlow

open Contrib.MaxFlowMinCut

noncomputable section

theorem common_denominator {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ b : I → ℤ, ∀ i, (D : ℝ) * (a i : ℝ) = b i := by
  let D := ∏ i, (a i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (a i).den_pos)
  let b : I → ℤ := fun i => (a i).num * (∏ j ∈ Finset.univ.erase i, (a j).den : ℕ)
  refine ⟨D, hD, b, fun i => ?_⟩
  have hd : D = (a i).den * ∏ j ∈ Finset.univ.erase i, (a j).den :=
    (Finset.mul_prod_erase Finset.univ (fun j => (a j).den) (Finset.mem_univ i)).symm
  rw [hd, Rat.cast_def]
  dsimp [b]
  push_cast
  have hden : ((a i).den : ℝ) ≠ 0 := by exact_mod_cast (a i).den_ne_zero
  field_simp

variable {N : Type*} [Fintype N] [DecidableEq N]

def scaleNetwork (Net : Network N) (d : ℝ) (hd : 0 < d) : Network N where
  cap u v := d * Net.cap u v
  capNonneg u v := mul_nonneg hd.le (Net.capNonneg u v)
  s := Net.s
  t := Net.t
  st := Net.st

def scaleFlow (Net : Network N) (d : ℝ) (hd : 0 < d) (P : Flow Net) :
    Flow (scaleNetwork Net d hd) where
  f u v := d * P.f u v
  skew u v := by rw [P.skew]; ring
  capacitated u v := mul_le_mul_of_nonneg_left (P.capacitated u v) hd.le
  conserved u hus hut := by
    rw [← Finset.mul_sum, P.conserved u hus hut, mul_zero]

def unscaleFlow (Net : Network N) (d : ℝ) (hd : 0 < d)
    (P : Flow (scaleNetwork Net d hd)) : Flow Net where
  f u v := P.f u v / d
  skew u v := by rw [P.skew]; ring
  capacitated u v := by
    apply (div_le_iff₀ hd).mpr
    have h := P.capacitated u v
    change P.f u v ≤ d * Net.cap u v at h
    nlinarith
  conserved u hus hut := by
    rw [← Finset.sum_div, P.conserved u hus hut, zero_div]

theorem scaleFlow_value (Net : Network N) (d : ℝ) (hd : 0 < d) (P : Flow Net) :
    (scaleFlow Net d hd P).value = d * P.value := by
  simp only [Flow.value, scaleFlow, scaleNetwork, Finset.mul_sum]

theorem unscaleFlow_value (Net : Network N) (d : ℝ) (hd : 0 < d)
    (P : Flow (scaleNetwork Net d hd)) :
    (unscaleFlow Net d hd P).value = P.value / d := by
  simp only [Flow.value, unscaleFlow, scaleNetwork, Finset.sum_div]

/-- A finite network with rational capacities has a rational maximum flow. -/
theorem exists_rational_maxflow (Net : Network N)
    (a : N → N → ℚ) (ha : ∀ u v, Net.cap u v = (a u v : ℝ)) :
    ∃ (P : Flow Net) (q : N → N → ℚ), (∀ u v, P.f u v = (q u v : ℝ)) ∧
      ∀ P' : Flow Net, P'.value ≤ P.value := by
  obtain ⟨D, hD, b, hb⟩ := common_denominator (fun uv : N × N => a uv.1 uv.2)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  let Net' := scaleNetwork Net (D : ℝ) hd
  have hcap : ∀ u v, Net'.cap u v = (b (u, v) : ℝ) := by
    intro u v
    change (D : ℝ) * Net.cap u v = _
    rw [ha]
    exact hb (u, v)
  obtain ⟨P, g, hg, hmax⟩ := Baranyai.exists_integral_maxflow Net' (fun u v => b (u, v)) hcap
  refine ⟨unscaleFlow Net D hd P, fun u v => (g u v : ℚ) / D, ?_, ?_⟩
  · intro u v
    change P.f u v / D = _
    rw [hg]
    norm_cast
  · intro P'
    rw [unscaleFlow_value]
    apply (le_div_iff₀ hd).mpr
    have h := hmax (scaleFlow Net D hd P')
    rw [scaleFlow_value] at h
    nlinarith

end

end UnifiedPSD.RationalFlow
