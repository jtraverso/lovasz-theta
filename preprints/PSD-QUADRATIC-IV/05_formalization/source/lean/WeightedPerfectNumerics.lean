import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! # Explicit rational tolerances for the matching repair argument

The rational parameters are executable arithmetic expressions. The real
lemmas verify their budgets and an effective inverse-radius exponent;
no matching or optimization algorithm is assumed.
-/

namespace UnifiedPSD.WeightedPerfectNumerics

def repairConstant (n : ℕ) : ℕ := 2 + 10 * n ^ 2

def toleranceQ (n B : ℕ) : ℚ := 1 / (8 * (repairConstant n : ℚ) * (B : ℚ))

def radiusQ (n B : ℕ) : ℚ := toleranceQ n B / (2 * (n : ℚ) ^ 2)

def inverseRadius (n B : ℕ) : ℕ := 16 * n ^ 2 * repairConstant n * B

noncomputable section

def tolerance (n B : ℕ) : ℝ := 1 / (8 * (repairConstant n : ℝ) * (B : ℝ))

def radius (n B : ℕ) : ℝ := tolerance n B / (2 * (n : ℝ) ^ 2)

@[simp] theorem toleranceQ_cast (n B : ℕ) : (toleranceQ n B : ℝ) = tolerance n B := by
  simp [toleranceQ, tolerance]

@[simp] theorem radiusQ_cast (n B : ℕ) : (radiusQ n B : ℝ) = radius n B := by
  simp [radiusQ, radius]

theorem repairConstant_cast (n : ℕ) :
    (repairConstant n : ℝ) = 2 + 10 * (n : ℝ) ^ 2 := by
  simp [repairConstant]

theorem one_le_repairConstant (n : ℕ) : (1 : ℝ) ≤ repairConstant n := by
  rw [repairConstant_cast]
  nlinarith [sq_nonneg (n : ℝ)]

theorem tolerance_pos (n B : ℕ) (hB : 1 ≤ B) : 0 < tolerance n B := by
  have hc : (0 : ℝ) < repairConstant n := lt_of_lt_of_le (by norm_num) (one_le_repairConstant n)
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hc) hb)

theorem tolerance_normalized (n B : ℕ) (hB : 1 ≤ B) :
    (repairConstant n : ℝ) * tolerance n B * B = 1 / 8 := by
  have hc : (repairConstant n : ℝ) ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (one_le_repairConstant n))
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  unfold tolerance
  field_simp

theorem tolerance_le_one (n B : ℕ) (hB : 1 ≤ B) : tolerance n B ≤ 1 := by
  have he := (tolerance_pos n B hB).le
  have hc := one_le_repairConstant n
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hprod : (1 : ℝ) ≤ (repairConstant n : ℝ) * B := by nlinarith
  have h := mul_le_mul_of_nonneg_left hprod he
  have hnorm := tolerance_normalized n B hB
  nlinarith

theorem radius_pos (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) : 0 < radius n B := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (tolerance_pos n B hB) (by positivity)

theorem radius_le_tolerance (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) :
    radius n B ≤ tolerance n B := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  apply (div_le_iff₀ hden).mpr
  have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by nlinarith)
    (tolerance_pos n B hB).le
  simpa using h

theorem radius_coordinate_bound (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) :
    radius n B ≤ tolerance n B / (2 * (n : ℝ)) := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (tolerance_pos n B hB).le (by positivity) (by nlinarith)

theorem radius_cut_bound (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) :
    (n : ℝ) ^ 2 * radius n B ≤ tolerance n B := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : (n : ℝ) ^ 2 * radius n B = tolerance n B / 2 := by
    unfold radius
    field_simp
  rw [h]
  have := (tolerance_pos n B hB).le
  linarith

/-- The repair error has slack: its product with the objective mass is at
most one eighth, even though the integer-gap argument only needs one quarter. -/
theorem repair_budget (n B : ℕ) (hB : 1 ≤ B) (L : ℝ)
    (hL : L ≤ B) : (2 + 10 * (n : ℝ) ^ 2) * tolerance n B * L ≤ 1 / 8 := by
  rw [← repairConstant_cast]
  have h := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (le_trans (by norm_num) (one_le_repairConstant n))
      (tolerance_pos n B hB).le)
  exact h.trans_eq (tolerance_normalized n B hB)

theorem score_budget (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : L ≤ B) :
    (tolerance n B + radius n B) * L ≤ 1 / 4 := by
  have hb := repair_budget n B hB L hL
  rw [← repairConstant_cast] at hb
  have hc := one_le_repairConstant n
  have he := (tolerance_pos n B hB).le
  have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg he hL0)
  have hr := mul_le_mul_of_nonneg_right (radius_le_tolerance n B hn hB) hL0
  nlinarith

theorem inverse_radius (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) :
    (radius n B)⁻¹ = (inverseRadius n B : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : (repairConstant n : ℝ) ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (one_le_repairConstant n))
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  simp only [radius, tolerance, inverseRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem inverse_radius_bit_bound (n B : ℕ) (hn : 4 ≤ n) (hB : 1 ≤ B) :
    (radius n B)⁻¹ ≤ (2 : ℝ) ^ (inverseRadius n B).size := by
  rw [inverse_radius n B hn hB]
  exact_mod_cast (Nat.lt_size_self (inverseRadius n B)).le

end
end UnifiedPSD.WeightedPerfectNumerics
