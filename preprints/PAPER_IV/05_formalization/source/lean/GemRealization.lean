import GemGramUpper

/-! # Explicit attaining Gram vectors for the gem parameter -/

open scoped BigOperators

namespace UnifiedPSD.GemRealization

open DiagonalCouplingSupport DiagonalCouplingMaximum GemAlgebra GemGramScalars GemGramUpper

noncomputable section

def parameter (l : ℝ) : ℝ := l ^ 2 / (l + 2)
def side (l : ℝ) : ℝ := Real.sqrt (1 - parameter l)
def height (l : ℝ) : ℝ := Real.sqrt (parameter l)

theorem parameter_bounds (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    0 < parameter l ∧ parameter l ≤ 1 := by
  have hd : 0 < l + 2 := by linarith
  constructor
  · exact div_pos (sq_pos_of_pos hl) hd
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl2) (show 0 ≤ l + 1 by linarith)]

theorem parameter_relation (l : ℝ) (hl : 0 < l) : l ^ 2 = parameter l * (l + 2) := by
  unfold parameter
  field_simp

theorem side_sq (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    side l ^ 2 = 1 - parameter l :=
  Real.sq_sqrt (sub_nonneg.mpr (parameter_bounds l hl hl2).2)

theorem height_sq (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    height l ^ 2 = parameter l := Real.sq_sqrt (parameter_bounds l hl hl2).1.le

def X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
def W : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
def Y (l : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![side l, 0, height l]
def Z (l : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, side l, height l]

def apexRaw (l : ℝ) : Fin 3 → ℝ :=
  ![height l * side l, height l * side l, l + parameter l]
def denominator (l : ℝ) : ℝ := Real.sqrt (normSq (apexRaw l))
def apex (l : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => apexRaw l i / denominator l)

theorem X_norm : ‖X‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit _).mp
  norm_num [normSq, Fin.sum_univ_succ]

theorem W_norm : ‖W‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit _).mp
  norm_num [normSq, Fin.sum_univ_succ]

theorem Y_norm (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) : ‖Y l‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit _).mp
  simp [normSq, Fin.sum_univ_succ, side_sq l hl hl2, height_sq l hl hl2]

theorem Z_norm (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) : ‖Z l‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit _).mp
  simp [normSq, Fin.sum_univ_succ, side_sq l hl hl2, height_sq l hl hl2]

theorem nonedges (l : ℝ) : inner ℝ X (Z l) = 0 ∧ inner ℝ X W = 0 ∧ inner ℝ (Y l) W = 0 := by
  simp [X, Y, Z, W, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]

theorem path_edges (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    inner ℝ X (Y l) = side l ∧ inner ℝ (Z l) W = side l ∧
      inner ℝ (Y l) (Z l) = parameter l := by
  simp [X, Y, Z, W, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ,
    ← pow_two, height_sq l hl hl2]

theorem apexRaw_normSq (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    normSq (apexRaw l) = 2 * parameter l * (1 - parameter l) + (l + parameter l) ^ 2 := by
  simp [normSq, apexRaw, Fin.sum_univ_succ, mul_pow, height_sq l hl hl2, side_sq l hl hl2]
  ring

theorem apexRaw_normSq_pos (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) : 0 < normSq (apexRaw l) := by
  rw [apexRaw_normSq l hl hl2]
  have hy := parameter_bounds l hl hl2
  have hsum : 0 < l + parameter l := by linarith [hy.1]
  exact add_pos_of_nonneg_of_pos
    (by nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)]) (sq_pos_of_pos hsum)

theorem denominator_pos (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) : 0 < denominator l :=
  Real.sqrt_pos.mpr (apexRaw_normSq_pos l hl hl2)

theorem denominator_sq (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    denominator l ^ 2 = 2 * parameter l * (1 - parameter l) + (l + parameter l) ^ 2 := by
  rw [denominator, Real.sq_sqrt (apexRaw_normSq_pos l hl hl2).le, apexRaw_normSq l hl hl2]

theorem apex_norm (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) : ‖apex l‖ = 1 := by
  exact (normSq_one_iff_euclidean_unit _).mp
    (normSq_normalized (apexRaw l) (apexRaw_normSq_pos l hl hl2))

theorem apex_inner_X (l : ℝ) : inner ℝ (apex l) X = height l * side l / denominator l := by
  simp [apex, X, apexRaw, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]

theorem apex_inner_W (l : ℝ) : inner ℝ (apex l) W = height l * side l / denominator l := by
  simp [apex, W, apexRaw, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]

theorem apex_inner_Y (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    inner ℝ (apex l) (Y l) = height l * (l + 1) / denominator l := by
  have hd := ne_of_gt (denominator_pos l hl hl2)
  simp [apex, Y, apexRaw, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  field_simp
  nlinarith [congrArg (fun q : ℝ => height l * q) (side_sq l hl hl2)]

theorem apex_inner_Z (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    inner ℝ (apex l) (Z l) = height l * (l + 1) / denominator l := by
  have hd := ne_of_gt (denominator_pos l hl hl2)
  simp [apex, Z, apexRaw, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  field_simp
  nlinarith [congrArg (fun q : ℝ => height l * q) (side_sq l hl hl2)]

theorem apex_value (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    apexValue X (Y l) (Z l) W (apex l) = l := by
  have hd := ne_of_gt (denominator_pos l hl hl2)
  unfold apexValue
  rw [apex_inner_X, apex_inner_W, apex_inner_Y l hl hl2, apex_inner_Z l hl hl2]
  apply (mul_right_cancel₀ (pow_ne_zero 2 hd))
  have hpoly : 2 * parameter l * (l + 1) ^ 2 - 2 * parameter l * (1 - parameter l) -
      l * (2 * parameter l * (1 - parameter l) + (l + parameter l) ^ 2) =
      -(l + parameter l) * (l ^ 2 - parameter l * (l + 2)) := by ring
  rw [← parameter_relation l hl, sub_self, mul_zero] at hpoly
  field_simp
  rw [denominator_sq l hl hl2]
  have hh := height_sq l hl hl2
  have hs := side_sq l hl hl2
  nlinarith only [hpoly, congrArg (fun q : ℝ => (l + 1) ^ 2 * q) hh,
    congrArg (fun q : ℝ => side l ^ 2 * q) hh,
    congrArg (fun q : ℝ => parameter l * q) hs]

theorem attained_value (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 2) :
    score X (Y l) (Z l) W (apex l) = gemH l := by
  have he := path_edges l hl hl2
  unfold score
  rw [he.1, he.2.1, he.2.2, apex_value l hl hl2, side_sq l hl hl2]
  have hd : l + 2 ≠ 0 := by linarith
  unfold parameter gemH
  field_simp
  ring

end

end UnifiedPSD.GemRealization
