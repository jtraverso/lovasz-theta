import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Rational series bounds for real powers

All computation-facing premises concern finite rational expressions. The
connection to the actual logarithm, exponential and real power is proved
here, so the numerical checks are not external axioms.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalPowerBounds

noncomputable section

def logSeries (z : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)

def logSeriesUpper (z : ℝ) (n : ℕ) : ℝ :=
  logSeries z n + 2 * z ^ (2 * n + 1) / (1 - z ^ 2)

def expSeries (y : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)

def expSeriesUpper (y : ℝ) (n : ℕ) : ℝ :=
  expSeries y n + 2 * y ^ n / (n.factorial : ℝ)

theorem neg_log_bounds (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) (n : ℕ) :
    logSeries ((1 - q) / (1 + q)) n ≤ -Real.log q ∧
      -Real.log q ≤ logSeriesUpper ((1 - q) / (1 + q)) n := by
  let z := (1 - q) / (1 + q)
  have hd : 0 < 1 + q := by linarith
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) hd.le
  have hz₁ : z < 1 := (div_lt_one hd).mpr (by linarith)
  have heq : (1 + z) / (1 - z) = q⁻¹ := by
    dsimp [z]
    field_simp [ne_of_gt hq]
    ring
  have hlo := Real.sum_range_le_log_div hz₀ hz₁ n
  have hhi := Real.log_div_le_sum_range_add hz₀ hz₁ n
  rw [heq, Real.log_inv] at hlo hhi
  change logSeries z n ≤ -Real.log q ∧ -Real.log q ≤ logSeriesUpper z n
  unfold logSeriesUpper logSeries
  constructor
  · nlinarith
  · rw [mul_div_assoc]
    nlinarith

theorem expSeries_le (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : expSeries y n ≤ Real.exp y :=
  Real.sum_le_exp_of_nonneg hy n

theorem exp_le_seriesUpper (y : ℝ) (hy : 0 ≤ y) (n : ℕ)
    (hn : y / (n + 1) ≤ 1 / 2) : Real.exp y ≤ expSeriesUpper y n := by
  have hc : ‖(y : ℂ)‖ / (n + 1) ≤ (1 / 2 : ℝ) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using hn
  have hb := Complex.exp_bound' (x := (y : ℂ)) (n := n) (by simpa using hc)
  have hb' : |Real.exp y - expSeries y n| ≤ y ^ n / (n.factorial : ℝ) * 2 := by
    simpa [expSeries, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using hb
  have hupper := (abs_sub_le_iff.mp hb').1
  unfold expSeriesUpper
  rw [mul_div_assoc]
  linarith

theorem power_as_reciprocal (q γ : ℝ) (hq : 0 < q) :
    q ^ γ = (Real.exp (γ * (-Real.log q)))⁻¹ := by
  rw [Real.rpow_def_of_pos hq, ← Real.exp_neg]
  congr 1
  ring

/-- A pair of finite rational log/exp checks certifies a true real-power interval. -/
theorem power_bounds_of_log_interval (q γ l u L U : ℝ) (m : ℕ)
    (hq : 0 < q) (hγ : 0 ≤ γ) (hl₀ : 0 ≤ l)
    (hl : l ≤ -Real.log q) (hu : -Real.log q ≤ u)
    (hL : L ≤ expSeries (γ * l) m)
    (hU : expSeriesUpper (γ * u) m ≤ U)
    (hL₀ : 0 < L) (hsmall : γ * u / (m + 1) ≤ 1 / 2) :
    U⁻¹ ≤ q ^ γ ∧ q ^ γ ≤ L⁻¹ := by
  have hlu : l ≤ u := hl.trans hu
  have hu₀ : 0 ≤ u := hl₀.trans hlu
  have hmlo : γ * l ≤ γ * (-Real.log q) := mul_le_mul_of_nonneg_left hl hγ
  have hmhi : γ * (-Real.log q) ≤ γ * u := mul_le_mul_of_nonneg_left hu hγ
  have hlower : L ≤ Real.exp (γ * (-Real.log q)) :=
    (hL.trans (expSeries_le _ (mul_nonneg hγ hl₀) m)).trans (Real.exp_le_exp.mpr hmlo)
  have hupper : Real.exp (γ * (-Real.log q)) ≤ U :=
    (Real.exp_le_exp.mpr hmhi).trans ((exp_le_seriesUpper _ (mul_nonneg hγ hu₀) m hsmall).trans hU)
  rw [power_as_reciprocal q γ hq]
  exact ⟨inv_anti₀ (Real.exp_pos _) hupper, inv_anti₀ hL₀ hlower⟩

theorem certified_power_bounds (q γ l u L U : ℝ) (n m : ℕ)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hγ : 0 ≤ γ) (hl₀ : 0 ≤ l)
    (hl : l ≤ logSeries ((1 - q) / (1 + q)) n)
    (hu : logSeriesUpper ((1 - q) / (1 + q)) n ≤ u)
    (hL : L ≤ expSeries (γ * l) m)
    (hU : expSeriesUpper (γ * u) m ≤ U)
    (hL₀ : 0 < L) (hsmall : γ * u / (m + 1) ≤ 1 / 2) :
    U⁻¹ ≤ q ^ γ ∧ q ^ γ ≤ L⁻¹ := by
  obtain ⟨hlo, hhi⟩ := neg_log_bounds q hq hq₁ n
  have hlu : l ≤ u := hl.trans (hlo.trans (hhi.trans hu))
  have hu₀ : 0 ≤ u := hl₀.trans hlu
  have hmlo : γ * l ≤ γ * (-Real.log q) := mul_le_mul_of_nonneg_left (hl.trans hlo) hγ
  have hmhi : γ * (-Real.log q) ≤ γ * u := mul_le_mul_of_nonneg_left (hhi.trans hu) hγ
  have hlower : L ≤ Real.exp (γ * (-Real.log q)) :=
    (hL.trans (expSeries_le _ (mul_nonneg hγ hl₀) m)).trans (Real.exp_le_exp.mpr hmlo)
  have hupper : Real.exp (γ * (-Real.log q)) ≤ U :=
    (Real.exp_le_exp.mpr hmhi).trans ((exp_le_seriesUpper _ (mul_nonneg hγ hu₀) m hsmall).trans hU)
  rw [power_as_reciprocal q γ hq]
  exact ⟨inv_anti₀ (Real.exp_pos _) hupper, inv_anti₀ hL₀ hlower⟩

end

end UnifiedPSD.RationalPowerBounds
