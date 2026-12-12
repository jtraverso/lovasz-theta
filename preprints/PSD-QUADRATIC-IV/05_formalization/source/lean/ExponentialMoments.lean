import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exact scalar moments for exponential local-minimum clocks -/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Real Set

namespace UnifiedPSD.ExponentialMoments

noncomputable section

theorem expMeasure_noAtoms (r : ℝ) : NullSingletonClass (expMeasure r) := by
  unfold expMeasure gammaMeasure
  infer_instance

theorem expMeasure_ae_nonneg {r : ℝ} (hr : 0 < r) :
    ∀ᵐ t ∂expMeasure r, 0 ≤ t := by
  let := isProbabilityMeasure_expMeasure hr
  have hzero : (expMeasure r).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
    norm_num
  have hzero' : expMeasure r (Iic 0) = 0 := (measureReal_eq_zero_iff (μ := expMeasure r) (s := Iic 0)).mp hzero
  have hneg : expMeasure r (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hzero'
  exact ae_iff.mpr (by simpa only [not_le, Iio] using hneg)

theorem expMeasure_tail {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = exp (-(r * t)) := by
  let := isProbabilityMeasure_expMeasure hr
  have hh := probReal_compl_eq_one_sub (μ := expMeasure r) (s := Iic t) measurableSet_Iic
  rw [compl_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left ht] at hh
  linarith

theorem expMeasure_integral_laplace {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    (∫ t, exp (-(a * t)) ∂expMeasure r) = r / (r + a) := by
  change (∫ t, exp (-(a * t)) ∂volume.withDensity (exponentialPDF r)) = _
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have htop : ∀ᵐ t ∂volume, exponentialPDF r t < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hpdf htop]
  have he : (fun t => (exponentialPDF r t).toReal • exp (-(a * t))) =
      (Ici 0).indicator (fun t => r * exp (-((r + a) * t))) := by
    funext t
    rw [exponentialPDF_eq]
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
      simp only [ite_eq_left ht, ENNReal.toReal_ofReal
        (mul_nonneg hr.le (exp_pos _).le), smul_eq_mul]
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    · simp [ht]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have hexp : (fun t : ℝ => exp (-((r + a) * t))) = fun t => exp (-(r + a) * t) := by
    funext t
    congr 1
    ring
  rw [hexp, integral_exp_mul_Ioi (by linarith : -(r + a) < 0) 0]
  simp only [mul_zero, exp_zero]
  field_simp [show r + a ≠ 0 by linarith]

theorem expMeasure_integrable_laplace {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Integrable (fun t => exp (-(a * t))) (expMeasure r) := by
  let := isProbabilityMeasure_expMeasure hr
  apply (integrable_const (1 : ℝ)).mono'
    (by fun_prop : AEStronglyMeasurable (fun t => exp (-(a * t))) (expMeasure r))
  filter_upwards [expMeasure_ae_nonneg hr] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht))

def Q (x t : ℝ) : ℝ := if 0 ≤ t then 1 - exp (-(x * t)) else 0

theorem Q_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 ≤ Q x t := by
  unfold Q
  split_ifs with ht
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx ht)))
  · exact le_rfl

theorem Q_le_one (x t : ℝ) : Q x t ≤ 1 := by
  unfold Q
  split_ifs <;> linarith [exp_pos (-(x * t))]

theorem measurable_Q (x : ℝ) : Measurable (Q x) := by
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem Q_integrable {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Integrable (Q x) (expMeasure s) := by
  let := isProbabilityMeasure_expMeasure hs
  apply (integrable_const (1 : ℝ)).mono' (measurable_Q x).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Q_nonneg hx t)]
    exact Q_le_one x t)

theorem Q_sq_integrable {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Integrable (fun t => Q x t ^ (2 : ℕ)) (expMeasure s) := by
  let := isProbabilityMeasure_expMeasure hs
  apply (integrable_const (1 : ℝ)).mono' ((measurable_Q x).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [Q_nonneg hx t, Q_le_one x t])

theorem Q_mean {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t, Q x t ∂expMeasure s) = x / (s + x) := by
  let := isProbabilityMeasure_expMeasure hs
  have he : Q x =ᵐ[expMeasure s] fun t => 1 - exp (-(x * t)) := by
    filter_upwards [expMeasure_ae_nonneg hs] with t ht
    simp [Q, ht]
  rw [integral_congr_ae he, integral_sub (integrable_const _) (expMeasure_integrable_laplace hs hx),
    integral_const, probReal_univ, smul_eq_mul, one_mul, expMeasure_integral_laplace hs hx]
  field_simp [show s + x ≠ 0 by linarith]
  ring

theorem Q_second_moment {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t, Q x t ^ (2 : ℕ) ∂expMeasure s) =
      2 * x ^ 2 / ((s + x) * (s + 2 * x)) := by
  let := isProbabilityMeasure_expMeasure hs
  have he : (fun t => Q x t ^ (2 : ℕ)) =ᵐ[expMeasure s]
      fun t => 1 - 2 * exp (-(x * t)) + exp (-((2 * x) * t)) := by
    filter_upwards [expMeasure_ae_nonneg hs] with t ht
    simp only [Q, ite_eq_left ht]
    have he : exp (-((2 * x) * t)) = exp (-(x * t)) ^ (2 : ℕ) := by
      rw [sq, ← exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hi := expMeasure_integrable_laplace hs hx
  have hi2 := expMeasure_integrable_laplace hs (show 0 ≤ 2 * x by linarith)
  have him : Integrable (fun t => 1 - 2 * exp (-(x * t))) (expMeasure s) :=
    (integrable_const _).sub (hi.const_mul 2)
  rw [integral_congr_ae he, integral_add him hi2,
    integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    expMeasure_integral_laplace hs hx, expMeasure_integral_laplace hs (by linarith : 0 ≤ 2 * x)]
  field_simp [show s + x ≠ 0 by linarith, show s + 2 * x ≠ 0 by linarith]
  ring

theorem Q_second_moment_le_twice_mean_sq {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t, Q x t ^ (2 : ℕ) ∂expMeasure s) ≤ 2 * (x / (s + x)) ^ 2 := by
  rw [Q_second_moment hs hx]
  have h₁ : 0 < s + x := by linarith
  have h₂ : 0 < s + 2 * x := by linarith
  rw [div_pow]
  calc
    2 * x ^ 2 / ((s + x) * (s + 2 * x)) ≤ 2 * x ^ 2 / (s + x) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h₁)
      nlinarith
    _ = _ := by ring

end

end UnifiedPSD.ExponentialMoments
