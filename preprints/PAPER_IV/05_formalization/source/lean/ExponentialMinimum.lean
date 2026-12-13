import ExponentialMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Topology.Order.Lattice

/-! # Minima of independent exponential clocks have the summed rate -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Real Set

namespace UnifiedPSD.ExponentialMinimum

open ExponentialMoments

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def minimum (S : Finset J) (hS : S.Nonempty) (clock : J → ℝ) : ℝ := S.inf' hS clock

omit [Fintype J] [DecidableEq J] in
theorem continuous_minimum (S : Finset J) (hS : S.Nonempty) : Continuous (minimum S hS) :=
  Continuous.finset_inf'_apply hS (fun j _ => continuous_apply j)

theorem expMeasure_tail_all {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ioi t) = if 0 ≤ t then exp (-(r * t)) else 1 := by
  let := isProbabilityMeasure_expMeasure hr
  have hh := probReal_compl_eq_one_sub (μ := expMeasure r) (s := Iic t) measurableSet_Iic
  rw [compl_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr] at hh
  split_ifs with ht
  · rw [ite_eq_left ht] at hh
    linarith
  · rw [ite_eq_right ht] at hh
    simpa only [sub_zero] using hh

omit [Fintype J] [DecidableEq J] in
theorem minimum_preimage_tail (S : Finset J) (hS : S.Nonempty) (t : ℝ) :
    minimum S hS ⁻¹' Ioi t = (S : Set J).pi (fun _ => Ioi t) := by
  ext clock
  simp only [Set.mem_preimage, Set.mem_Ioi, minimum, Finset.lt_inf'_iff, Set.mem_pi,
    Finset.mem_coe]

omit [DecidableEq J] in
theorem minimum_hasLaw (x : J → ℝ) (hx : ∀ j, 0 < x j) (S : Finset J) (hS : S.Nonempty) :
    HasLaw (minimum S hS) (expMeasure (∑ j ∈ S, x j))
      (Measure.pi (fun j => expMeasure (x j))) := by
  let μ := Measure.pi (fun j => expMeasure (x j))
  let σ := ∑ j ∈ S, x j
  have hσ : 0 < σ := Finset.sum_pos (fun j _ => hx j) hS
  let : ∀ j, IsProbabilityMeasure (expMeasure (x j)) := fun j => isProbabilityMeasure_expMeasure (hx j)
  let := isProbabilityMeasure_expMeasure hσ
  have hmeas := (continuous_minimum S hS).measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.eq_of_cdf
  ext t
  have htail : (μ.map (minimum S hS)).real (Ioi t) = (expMeasure σ).real (Ioi t) := by
    have hrect : (μ.map (minimum S hS)).real (Ioi t) =
        ∏ j ∈ S, (expMeasure (x j)).real (Ioi t) := by
      rw [Measure.real, Measure.map_apply hmeas measurableSet_Ioi,
        minimum_preimage_tail, Measure.pi_pi_finset, ENNReal.toReal_prod]
      rfl
    rw [hrect, expMeasure_tail_all hσ]
    by_cases ht : 0 ≤ t
    · simp only [expMeasure_tail_all, hx, ite_eq_left ht]
      rw [← Real.exp_sum]
      congr 1
      simp only [σ, Finset.sum_neg_distrib, ← Finset.sum_mul]
    · simp only [expMeasure_tail_all, hx, ite_eq_right ht, Finset.prod_const_one]
  have h₁ := probReal_compl_eq_one_sub (μ := μ.map (minimum S hS))
    (s := Iic t) measurableSet_Iic
  have h₂ := probReal_compl_eq_one_sub (μ := expMeasure σ) (s := Iic t) measurableSet_Iic
  rw [compl_Iic] at h₁ h₂
  rw [cdf_eq_real, cdf_eq_real]
  change (μ.map (minimum S hS)).real (Iic t) = (expMeasure σ).real (Iic t)
  linarith

omit [DecidableEq J] in
theorem minimum_Q_mean (x : J → ℝ) (hx : ∀ j, 0 < x j) (S : Finset J) (hS : S.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ clock, Q a (minimum S hS clock) ∂Measure.pi (fun j => expMeasure (x j))) =
      a / ((∑ j ∈ S, x j) + a) := by
  have hh := (minimum_hasLaw x hx S hS).integral_comp (measurable_Q a).aestronglyMeasurable
  change (∫ clock, Q a (minimum S hS clock) ∂Measure.pi (fun j => expMeasure (x j))) = _ at hh
  rw [hh, Q_mean (Finset.sum_pos (fun j _ => hx j) hS) ha]

omit [DecidableEq J] in
theorem minimum_Q_second_moment (x : J → ℝ) (hx : ∀ j, 0 < x j)
    (S : Finset J) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    (∫ clock, Q a (minimum S hS clock) ^ (2 : ℕ) ∂Measure.pi (fun j => expMeasure (x j))) =
      2 * a ^ 2 / (((∑ j ∈ S, x j) + a) * ((∑ j ∈ S, x j) + 2 * a)) := by
  have hh := (minimum_hasLaw x hx S hS).integral_comp
    ((measurable_Q a).pow_const 2).aestronglyMeasurable
  change (∫ clock, Q a (minimum S hS clock) ^ (2 : ℕ)
    ∂Measure.pi (fun j => expMeasure (x j))) = _ at hh
  rw [hh, Q_second_moment (Finset.sum_pos (fun j _ => hx j) hS) ha]

end

end UnifiedPSD.ExponentialMinimum
