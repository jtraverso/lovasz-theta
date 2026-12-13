import TriangleElliptope
import Mathlib.NumberTheory.Real.Irrational

/-!
# The global irrational four-clique objective

The upper bound ranges over every real Gram realization. Its proof uses
positive semidefiniteness of a three-vector Gram determinant and ordinary
Cauchy--Schwarz inequalities, rather than an assumed spectral reduction.
-/

namespace UnifiedPSD.K4GramBound

open TriangleElliptope TriangleSupportScalar

noncomputable section

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gram3_schur (X Y V : H) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hV : ‖V‖ = 1) :
    (inner ℝ V X) ^ 2 + (inner ℝ V Y) ^ 2 -
      2 * inner ℝ X Y * inner ℝ V X * inner ℝ V Y ≤ 1 - (inner ℝ X Y) ^ 2 := by
  let U : Fin 3 → H := ![X, Y, V]
  have hd := (Matrix.posSemidef_gram ℝ U).det_nonneg
  have hYX : inner ℝ Y X = inner ℝ X Y := real_inner_comm X Y
  have hXV : inner ℝ X V = inner ℝ V X := real_inner_comm V X
  have hYV : inner ℝ Y V = inner ℝ V Y := real_inner_comm V Y
  simp [Matrix.det_fin_three, Matrix.gram_apply, U,
    hX, hY, hV, hYX, hXV, hYV] at hd
  nlinarith [hd]

theorem positive_pair_bound (X Y V : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hV : ‖V‖ = 1) :
    (inner ℝ V X) ^ 2 + (inner ℝ V Y) ^ 2 ≤ 1 + |inner ℝ X Y| := by
  let a := inner ℝ V X
  let b := inner ℝ V Y
  let t := inner ℝ X Y
  let W := a • X + b • Y
  have hnorm : ‖W‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * t :=
    combined_norm_sq a b X Y hX hY
  have hlin : a ^ 2 + b ^ 2 ≤ ‖W‖ := by
    have h := (le_abs_self (inner ℝ V W)).trans (abs_real_inner_le_norm V W)
    simpa [W, a, b, inner_add_right, inner_smul_right, hV, pow_two] using h
  have hs : (a ^ 2 + b ^ 2) ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b * t := by
    nlinarith [norm_nonneg W, sq_nonneg a, sq_nonneg b]
  have hmul : 2 * a * b * t ≤ |t| * (a ^ 2 + b ^ 2) := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      nlinarith [mul_nonneg ht (sq_nonneg (a - b))]
    · have ht' := le_of_lt (lt_of_not_ge ht)
      rw [abs_of_nonpos ht']
      nlinarith [mul_nonneg (neg_nonneg.mpr ht') (sq_nonneg (a + b))]
  change a ^ 2 + b ^ 2 ≤ 1 + |t|
  by_contra h
  have hgt := lt_of_not_ge h
  have hp : 0 < a ^ 2 + b ^ 2 := by linarith [abs_nonneg t]
  have hm := mul_pos hp (sub_pos.mpr hgt)
  nlinarith [hs, hmul]

theorem negative_pair_bound (X Y V : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hV : ‖V‖ = 1) :
    (inner ℝ V Y) ^ 2 - (inner ℝ V X) ^ 2 ≤
      Real.sqrt (1 - (inner ℝ X Y) ^ 2) := by
  let a := inner ℝ V X
  let b := inner ℝ V Y
  let t := inner ℝ X Y
  let W := (-a) • X + b • Y
  have hnorm : ‖W‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * t := by
    simpa [radicand, W, t, sub_eq_add_neg] using combined_norm_sq (-a) b X Y hX hY
  have hlin : b ^ 2 - a ^ 2 ≤ ‖W‖ := by
    have h := (le_abs_self (inner ℝ V W)).trans (abs_real_inner_le_norm V W)
    simpa [W, a, b, inner_add_right, inner_smul_right, hV, pow_two, sub_eq_add_neg,
      add_comm] using h
  have hg := gram3_schur X Y V hX hY hV
  change a ^ 2 + b ^ 2 - 2 * t * a * b ≤ 1 - t ^ 2 at hg
  have hw : ‖W‖ ^ 2 ≤ 1 - t ^ 2 := by nlinarith [hnorm, hg]
  have hr : 0 ≤ 1 - t ^ 2 := (sq_nonneg _).trans hw
  have hs := Real.sq_sqrt hr
  have hn := Real.sqrt_nonneg (1 - t ^ 2)
  change b ^ 2 - a ^ 2 ≤ Real.sqrt (1 - t ^ 2)
  nlinarith [norm_nonneg W, hw, hlin]

def score (U : Fin 4 → H) : ℝ :=
  (inner ℝ (U 0) (U 1)) ^ 2 + (inner ℝ (U 1) (U 2)) ^ 2 +
    (inner ℝ (U 2) (U 3)) ^ 2 - (inner ℝ (U 0) (U 3)) ^ 2

/-- The bound is valid in every ambient real inner-product space. -/
theorem score_le (U : Fin 4 → H) (hU : ∀ i, ‖U i‖ = 1) :
    score U ≤ 1 + Real.sqrt 2 := by
  have hp := positive_pair_bound (U 0) (U 2) (U 1) (hU 0) (hU 2) (hU 1)
  have hn := negative_pair_bound (U 0) (U 2) (U 3) (hU 0) (hU 2) (hU 3)
  let t := inner ℝ (U 0) (U 2)
  have ht : |t| ≤ 1 := by simpa [t, hU] using abs_real_inner_le_norm (U 0) (U 2)
  have hr : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  have hs := Real.sq_sqrt hr
  have hs0 := Real.sqrt_nonneg (1 - t ^ 2)
  have htwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have htwo0 := Real.sqrt_nonneg (2 : ℝ)
  have hb : |t| + Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 2 := by
    nlinarith [sq_nonneg (|t| - Real.sqrt (1 - t ^ 2)), sq_abs t]
  unfold score
  rw [real_inner_comm (U 1) (U 0), real_inner_comm (U 3) (U 2),
    real_inner_comm (U 3) (U 0)]
  change (inner ℝ (U 1) (U 0)) ^ 2 + (inner ℝ (U 1) (U 2)) ^ 2 ≤ 1 + |t| at hp
  change (inner ℝ (U 3) (U 2)) ^ 2 - (inner ℝ (U 3) (U 0)) ^ 2 ≤
    Real.sqrt (1 - t ^ 2) at hn
  linarith

end Inner

end

end UnifiedPSD.K4GramBound
