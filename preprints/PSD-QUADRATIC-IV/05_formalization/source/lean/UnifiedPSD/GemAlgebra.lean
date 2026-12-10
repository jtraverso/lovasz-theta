import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Global scalar bound after the gem's spectral reduction

These statements discharge the nonlinear inequalities used after the
Schur-complement/eigenvalue step. They do not assert that the matrix-to-scalar
reduction has already been formalized. Every hypothesis below is an explicit
scalar PSD or singularity condition, not an imported unproved theorem.
-/

namespace UnifiedPSD.GemAlgebra

noncomputable def gemH (l : ℝ) : ℝ :=
  2 + l - l ^ 2 + 2 * l ^ 3 / (l + 2) ^ 2

theorem gem_pair_sum_lower (p q y : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y) (hpq : y ^ 2 ≤ p * q) :
    2 * y ≤ p + q := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * y) (by linarith : 0 ≤ p + q)).mp
  nlinarith [sq_nonneg (p - q)]

theorem gem_singular_sum_lower (l p q y : ℝ)
    (hl : 0 ≤ l) (hy : 0 ≤ y) (hp : p ≤ l ^ 2) (hq : q ≤ l ^ 2)
    (hdet : (l ^ 2 - p) * (l ^ 2 - q) = y ^ 2 * (l + 1) ^ 2) :
    2 * (l + 1) * y ≤ 2 * l ^ 2 - p - q := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * (l + 1) * y)
    (by linarith : 0 ≤ 2 * l ^ 2 - p - q)).mp
  nlinarith [sq_nonneg (p - q)]

theorem gem_cross_bound (l p q y : ℝ)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hpq : y ^ 2 ≤ p * q) (hlp : p ≤ l ^ 2) (hlq : q ≤ l ^ 2)
    (hdet : (l ^ 2 - p) * (l ^ 2 - q) = y ^ 2 * (l + 1) ^ 2) :
    y * (l + 2) ≤ l ^ 2 := by
  have h1 := gem_pair_sum_lower p q y hp hq hy hpq
  have h2 := gem_singular_sum_lower l p q y hl hy hlp hlq hdet
  nlinarith

/-- The bound is uniform over all scalar tuples produced by the PSD spectral
reduction; no equality or symmetry between the two endpoint defects is used. -/
theorem gem_objective_le (l p q y : ℝ)
    (hl : 0 < l) (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hpq : y ^ 2 ≤ p * q) (hlp : p ≤ l ^ 2) (hlq : q ≤ l ^ 2)
    (hdet : (l ^ 2 - p) * (l ^ 2 - q) = y ^ 2 * (l + 1) ^ 2) :
    2 - p - q - y ^ 2 + l ≤ gemH l := by
  have hl0 : 0 ≤ l := le_of_lt hl
  have hd : 0 < l + 2 := by linarith
  have hcross := gem_cross_bound l p q y hl0 hp hq hy hpq hlp hlq hdet
  have hsq : y ^ 2 * (l + 2) ^ 2 ≤ l ^ 4 := by
    have hh := (sq_le_sq₀ (mul_nonneg hy (le_of_lt hd)) (sq_nonneg l)).mpr hcross
    nlinarith only [hh]
  have hbase : l * (2 - p - q - y ^ 2 + l) ≤
      l * (2 + l - l ^ 2) + 2 * y ^ 2 := by
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hdet, hpq]
  have hid : (l * (l + 2) ^ 2) * gemH l =
      l * (l + 2) ^ 2 * (2 + l - l ^ 2) + 2 * l ^ 4 := by
    unfold gemH
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg (l + 2))
  apply (mul_le_mul_iff_left₀ (show 0 < l * (l + 2) ^ 2 by positivity)).mp
  rw [mul_comm (gemH l) (l * (l + 2) ^ 2), hid]
  nlinarith only [hmul, hsq]

theorem gem_gap_identity (l : ℝ) (hl : 0 ≤ l) :
    (5 / 2 - gemH l) * (2 * (l + 2) ^ 2) =
      2 * l ^ 4 + 2 * l ^ 3 + (l - 2) ^ 2 := by
  have hd : l + 2 ≠ 0 := by linarith
  unfold gemH
  field_simp
  ring

theorem gemH_lt_five_halves (l : ℝ) (hl : 0 ≤ l) : gemH l < 5 / 2 := by
  have hd : 0 < 2 * (l + 2) ^ 2 := by positivity
  have hn : 0 < 2 * l ^ 4 + 2 * l ^ 3 + (l - 2) ^ 2 := by
    rcases eq_or_lt_of_le hl with h | h
    · subst l
      norm_num
    · positivity
  have hprod : 0 < (5 / 2 - gemH l) * (2 * (l + 2) ^ 2) := by
    rw [gem_gap_identity l hl]
    exact hn
  have hg : 0 < 5 / 2 - gemH l := (mul_pos_iff_of_pos_right hd).mp hprod
  linarith

theorem gem_rational_lower_witness : gemH (2 / 3) = 83 / 36 := by
  norm_num [gemH]

theorem gem_lower_witness_gt_nine_quarters : 9 / 4 < gemH (2 / 3) := by
  rw [gem_rational_lower_witness]
  norm_num

end UnifiedPSD.GemAlgebra
