import C4PowerCertificate

/-! # The four strict real inequalities in Appendix B

Every real-power enclosure is derived from proved log/exp remainder bounds.
All final arithmetic is checked by the Lean kernel.
-/

namespace UnifiedPSD.C4Arithmetic

open C4LogCertificate C4PowerCertificate

noncomputable section

def rhoMinus : ℝ := 2457914286470267 / 2000000000000000
def rhoPlus : ℝ := 614478571617567 / 500000000000000
def thetaWitness : ℝ := q0
def thetaMinus : ℝ := q2
def thetaPlus : ℝ := q4

def F (ρ θ : ℝ) : ℝ := (1 - θ) ^ ρ + 2 * θ ^ ρ - 2 * (θ ^ ρ) ^ 2
def derivativeTest (ρ θ : ℝ) : ℝ :=
  2 * θ ^ (ρ - 1) * (1 - 2 * θ ^ ρ) - (1 - θ) ^ (ρ - 1)

theorem small_quadratic_mono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    2 * x - 2 * x ^ 2 ≤ 2 * y - 2 * y ^ 2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - x - y by linarith)
  nlinarith

theorem derivative_interval {a b c al au bl bu cl cu : ℝ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu) (hc : cl ≤ c ∧ c ≤ cu)
    (hal : 0 ≤ al) (hbu : bu ≤ 1 / 2) :
    2 * al * (1 - 2 * bu) - cu ≤ 2 * a * (1 - 2 * b) - c ∧
      2 * a * (1 - 2 * b) - c ≤ 2 * au * (1 - 2 * bl) - cl := by
  constructor
  · have hp := mul_le_mul (show 2 * al ≤ 2 * a by linarith [ha.1])
      (show 1 - 2 * bu ≤ 1 - 2 * b by linarith [hb.2])
      (show 0 ≤ 1 - 2 * bu by linarith)
      (show 0 ≤ 2 * a by linarith [ha.1])
    linarith [hc.2]
  · have hp := mul_le_mul (show 2 * a ≤ 2 * au by linarith [ha.2])
      (show 1 - 2 * b ≤ 1 - 2 * bl by linarith [hb.1])
      (show 0 ≤ 1 - 2 * b by linarith [hb.2])
      (show 0 ≤ 2 * au by linarith [ha.1, ha.2])
    linarith [hc.1]

theorem lower_obstruction :
    (23304 / 100000000000000000000 : ℝ) < F rhoMinus thetaWitness - 1 := by
  have ha := lower_large_bounds
  have hb := lower_small_bounds
  have hbhalf : q0 ^ rhoMinus ≤ 1 / 2 := hb.2.trans (by norm_num [lower_small_hi])
  have hp := small_quadratic_mono hb.1 hbhalf
  have hgap : (23304 / 100000000000000000000 : ℝ) <
      lower_large_lo + 2 * lower_small_lo - 2 * lower_small_lo ^ 2 - 1 := by
    norm_num [lower_large_lo, lower_small_lo]
  have heq : 1 - thetaWitness = q1 := by norm_num [thetaWitness, q0, q1]
  unfold F
  rw [heq]
  change _ < q1 ^ rhoMinus + 2 * q0 ^ rhoMinus - 2 * (q0 ^ rhoMinus) ^ 2 - 1
  dsimp [rhoMinus]
  linarith [ha.1]

theorem derivative_left_positive :
    (10785 / 1000000000000000000000000 : ℝ) < derivativeTest rhoPlus thetaMinus := by
  have heq : 1 - thetaMinus = q3 := by norm_num [thetaMinus, q2, q3]
  have hexp : rhoPlus - 1 = (114478571617567 / 500000000000000 : ℝ) := by norm_num [rhoPlus]
  have hbound := derivative_interval left_derivative_small_bounds left_small_bounds
    left_derivative_large_bounds (by norm_num [left_derivative_small_lo])
    (by norm_num [left_small_hi])
  have hgap : (10785 / 1000000000000000000000000 : ℝ) <
      2 * left_derivative_small_lo * (1 - 2 * left_small_hi) - left_derivative_large_hi := by
    norm_num [left_derivative_small_lo, left_small_hi, left_derivative_large_hi]
  unfold derivativeTest
  rw [heq, hexp]
  exact hgap.trans_le hbound.1

theorem derivative_right_negative :
    derivativeTest rhoPlus thetaPlus < (-17278 / 1000000000000000000000000 : ℝ) := by
  have heq : 1 - thetaPlus = q5 := by norm_num [thetaPlus, q4, q5]
  have hexp : rhoPlus - 1 = (114478571617567 / 500000000000000 : ℝ) := by norm_num [rhoPlus]
  have hbound := derivative_interval right_derivative_small_bounds right_small_bounds
    right_derivative_large_bounds (by norm_num [right_derivative_small_lo])
    (by norm_num [right_small_hi])
  have hgap : 2 * right_derivative_small_hi * (1 - 2 * right_small_lo) -
      right_derivative_large_lo < (-17278 / 1000000000000000000000000 : ℝ) := by
    norm_num [right_derivative_small_hi, right_small_lo, right_derivative_large_lo]
  unfold derivativeTest
  rw [heq, hexp]
  exact hbound.2.trans_lt hgap

theorem upper_box_gap :
    (1 - thetaMinus) ^ rhoPlus + 2 * thetaPlus ^ rhoPlus -
      2 * (thetaPlus ^ rhoPlus) ^ 2 - 1 < (-27023 / 1000000000000000000000 : ℝ) := by
  have ha := upper_large_bounds
  have hb := right_small_bounds
  have hp := small_quadratic_mono hb.2 (by norm_num [right_small_hi])
  have hgap : upper_large_hi + 2 * right_small_hi - 2 * right_small_hi ^ 2 - 1 <
      (-27023 / 1000000000000000000000 : ℝ) := by
    norm_num [upper_large_hi, right_small_hi]
  have heq : 1 - thetaMinus = q3 := by norm_num [thetaMinus, q2, q3]
  rw [heq]
  change q3 ^ rhoPlus + 2 * q4 ^ rhoPlus - 2 * (q4 ^ rhoPlus) ^ 2 - 1 < _
  dsimp [rhoPlus]
  linarith [ha.2]

theorem upper_box_negative (θ : ℝ) (hθ : θ ∈ Set.Icc thetaMinus thetaPlus) :
    F rhoPlus θ < 1 := by
  have hm : 0 ≤ thetaMinus := by norm_num [thetaMinus, q2]
  have hp : thetaPlus ≤ 1 / 2 := by norm_num [thetaPlus, q4]
  have hρ : 0 ≤ rhoPlus := by norm_num [rhoPlus]
  have ha : (1 - θ) ^ rhoPlus ≤ (1 - thetaMinus) ^ rhoPlus :=
    Real.rpow_le_rpow (by linarith [hθ.2]) (by linarith [hθ.1]) hρ
  have hb : θ ^ rhoPlus ≤ thetaPlus ^ rhoPlus :=
    Real.rpow_le_rpow (by linarith [hθ.1]) hθ.2 hρ
  have hbhalf : thetaPlus ^ rhoPlus ≤ 1 / 2 :=
    right_small_bounds.2.trans (by norm_num [right_small_hi])
  have hpoly := small_quadratic_mono hb hbhalf
  have hgap := upper_box_gap
  unfold F
  linarith

end

end UnifiedPSD.C4Arithmetic
