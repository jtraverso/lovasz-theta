import RationalPowerBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact positive-series remainder estimates used in Appendix B. -/

open scoped BigOperators

namespace UnifiedPSD.SeriesTailBounds

noncomputable section

theorem geometric_tail_bound (a : ℕ → ℝ) (s : ℝ) (hs : HasSum a s)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hstep : ∀ k, n ≤ k → a (k + 1) ≤ r * a k) :
    (∑ k ∈ Finset.range n, a k) ≤ s ∧
      s ≤ (∑ k ∈ Finset.range n, a k) + a n / (1 - r) := by
  have htail := (hasSum_nat_add_iff' n).mpr hs
  have hgeom : ∀ k, a (k + n) ≤ a n * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a (k + 1 + n) = a (k + n + 1) := by congr 1; omega
        _ ≤ r * a (k + n) := hstep _ (by omega)
        _ ≤ r * (a n * r ^ k) := mul_le_mul_of_nonneg_left ih hr₀
        _ = a n * r ^ (k + 1) := by rw [pow_succ]; ring
  have hg := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (a n)
  have hbound := htail.summable.tsum_le_tsum hgeom hg.summable
  rw [htail.tsum_eq, hg.tsum_eq] at hbound
  have hlo := hs.summable.sum_le_tsum (Finset.range n) (fun i _ => ha i)
  rw [hs.tsum_eq] at hlo
  constructor
  · exact hlo
  · rw [← div_eq_mul_inv] at hbound
    linarith

def sharpLogUpper (z : ℝ) (n : ℕ) : ℝ :=
  RationalPowerBounds.logSeries z n +
    2 * z ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2))

/-- The precise logarithm tail printed as (B.4). -/
theorem log_bounds_sharp (q : ℝ) (hq : 0 < q) (hq₁ : q ≤ 1) (n : ℕ) :
    RationalPowerBounds.logSeries ((1 - q) / (1 + q)) n ≤ -Real.log q ∧
      -Real.log q ≤ sharpLogUpper ((1 - q) / (1 + q)) n := by
  let z := (1 - q) / (1 + q)
  have hd : 0 < 1 + q := by linarith
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) hd.le
  have hz₁ : z < 1 := (div_lt_one hd).mpr (by linarith)
  have hzabs : |z| < 1 := by simpa [abs_of_nonneg hz₀] using hz₁
  let a : ℕ → ℝ := fun k => 2 * z ^ (2 * k + 1) / (2 * k + 1)
  have hsum : HasSum a (-Real.log q) := by
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one hzabs
    have heq : (1 + z) / (1 - z) = q⁻¹ := by
      dsimp [z]
      field_simp [ne_of_gt hq]
      ring
    rw [← Real.log_div (by linarith : 1 + z ≠ 0) (by linarith : 1 - z ≠ 0),
      heq, Real.log_inv] at hs
    convert hs using 1
    ext k
    dsimp [a]
    ring
  have hstep : ∀ k, n ≤ k → a (k + 1) ≤ z ^ 2 * a k := by
    intro k _
    dsimp [a]
    have hk : (0 : ℝ) < 2 * k + 1 := by positivity
    have hk' : (0 : ℝ) < 2 * (k + 1) + 1 := by positivity
    have hp : z ^ (2 * (k + 1) + 1) = z ^ (2 * k + 1) * z ^ 2 := by
      rw [← pow_add]
      congr 1
    rw [hp]
    push_cast
    calc
      2 * (z ^ (2 * k + 1) * z ^ 2) / (2 * (k + 1) + 1)
          ≤ 2 * (z ^ (2 * k + 1) * z ^ 2) / (2 * k + 1) := by
            exact div_le_div_of_nonneg_left (by positivity) hk (by linarith)
      _ = z ^ 2 * (2 * z ^ (2 * k + 1) / (2 * k + 1)) := by ring
  have hb := geometric_tail_bound a _ hsum (fun k => by dsimp [a]; positivity)
    n (z ^ 2) (sq_nonneg z) (by nlinarith) hstep
  have hfin : (∑ k ∈ Finset.range n, a k) = RationalPowerBounds.logSeries z n := by
    simp only [a, RationalPowerBounds.logSeries, mul_div_assoc, Finset.mul_sum]
  rw [hfin] at hb
  refine ⟨hb.1, ?_⟩
  change -Real.log q ≤ sharpLogUpper z n
  simpa only [sharpLogUpper, a, div_div] using hb.2

/-- The partial exponential sum E_m from (B.5), inclusive of degree m. -/
def E (y : ℝ) (m : ℕ) : ℝ := RationalPowerBounds.expSeries y (m + 1)

def R (y : ℝ) (m : ℕ) : ℝ :=
  y ^ (m + 1) / ((m + 1).factorial * (1 - y / (m + 2)))

/-- The precise exponential tail printed as (B.5). -/
theorem exp_bounds_sharp (y : ℝ) (hy : 0 ≤ y) (m : ℕ) (hm : y < m + 2) :
    E y m ≤ Real.exp y ∧ Real.exp y ≤ E y m + R y m := by
  let a : ℕ → ℝ := fun k => y ^ k / (k.factorial : ℝ)
  have hs : HasSum a (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hr₀ : 0 ≤ y / (m + 2) := by positivity
  have hr₁ : y / (m + 2) < 1 := (div_lt_one (by positivity)).mpr hm
  have hstep : ∀ k, m + 1 ≤ k → a (k + 1) ≤ y / (m + 2) * a k := by
    intro k hk
    have hk' : (m : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast (show m + 2 ≤ k + 1 by omega)
    dsimp [a]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    calc
      y ^ k * y / ((k + 1) * k.factorial)
          = y / (k + 1) * (y ^ k / k.factorial) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
      _ ≤ y / (m + 2) * (y ^ k / k.factorial) := by gcongr
  have hb := geometric_tail_bound a _ hs (fun k => by dsimp [a]; positivity)
    (m + 1) (y / (m + 2)) hr₀ hr₁ hstep
  refine ⟨hb.1, ?_⟩
  simpa only [E, R, RationalPowerBounds.expSeries, a, div_div] using hb.2


theorem E_pos (y : ℝ) (hy : 0 ≤ y) (m : ℕ) : 0 < E y m := by
  have hzero : 0 ∈ Finset.range (m + 1) := by simp
  have hb := Finset.single_le_sum
    (f := fun k : ℕ => y ^ k / (k.factorial : ℝ))
    (fun k (_ : k ∈ Finset.range (m + 1)) => by positivity) hzero
  norm_num at hb
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hb

/-- Reciprocation gives the exact real-power enclosure (B.6). -/
theorem power_bounds_sharp (q γ l u : ℝ) (hq : 0 < q) (hγ : 0 ≤ γ)
    (hl₀ : 0 ≤ l) (hl : l ≤ -Real.log q) (hu : -Real.log q ≤ u)
    (m : ℕ) (hm : γ * u < m + 2) :
    (E (γ * u) m + R (γ * u) m)⁻¹ ≤ q ^ γ ∧
      q ^ γ ≤ (E (γ * l) m)⁻¹ := by
  have hu₀ : 0 ≤ u := hl₀.trans (hl.trans hu)
  have hlo : E (γ * l) m ≤ Real.exp (γ * (-Real.log q)) :=
    (RationalPowerBounds.expSeries_le _ (mul_nonneg hγ hl₀) (m + 1)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hγ))
  have hhi : Real.exp (γ * (-Real.log q)) ≤ E (γ * u) m + R (γ * u) m :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hγ)).trans
      (exp_bounds_sharp _ (mul_nonneg hγ hu₀) m hm).2
  rw [RationalPowerBounds.power_as_reciprocal q γ hq]
  exact ⟨inv_anti₀ (Real.exp_pos _) hhi, inv_anti₀ (E_pos _ (mul_nonneg hγ hl₀) m) hlo⟩

end

end UnifiedPSD.SeriesTailBounds
