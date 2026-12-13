import K4GramBound
import UnifiedPSD.GemAlgebra
import Mathlib.Tactic

/-!
# Scalar constraints extracted from an arbitrary gem path realization

Signs of path correlations are unrestricted. The scalar cross parameter is
their absolute value, so no sign-normalization hypothesis is needed.
-/

open Matrix

namespace UnifiedPSD.GemGramScalars

open TriangleElliptope TriangleSupportScalar

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def apexValue (X Y Z W v : H) : ℝ :=
  (inner ℝ v Y) ^ 2 + (inner ℝ v Z) ^ 2 -
    (inner ℝ v X) ^ 2 - (inner ℝ v W) ^ 2

def defect (X Y : H) : ℝ := 1 - (inner ℝ X Y) ^ 2

theorem defect_nonneg (X Y : H) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) : 0 ≤ defect X Y := by
  have h : |inner ℝ X Y| ≤ 1 := by simpa [hX, hY] using abs_real_inner_le_norm X Y
  dsimp [defect]
  nlinarith [abs_le.mp h]

theorem residual_norm_sq (X Y : H) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    ‖Y - inner ℝ X Y • X‖ ^ 2 = defect X Y := by
  have h := combined_norm_sq 1 (-inner ℝ X Y) Y X hY hX
  have hc : inner ℝ Y X = inner ℝ X Y := real_inner_comm X Y
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, radicand, hc] at h
  dsimp [defect]
  nlinarith [h]

theorem path_defects (X Y Z W : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1) (hW : ‖W‖ = 1)
    (hXZ : inner ℝ X Z = 0) (hXW : inner ℝ X W = 0) (hYW : inner ℝ Y W = 0) :
    |inner ℝ Y Z| ^ 2 ≤ defect X Y * defect W Z := by
  let A := Y - inner ℝ X Y • X
  let B := Z - inner ℝ W Z • W
  have hab : inner ℝ A B = inner ℝ Y Z := by
    simp [A, B, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hXZ, hXW, hYW]
  have hc := abs_real_inner_le_norm A B
  rw [hab] at hc
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mpr hc
  rw [mul_pow] at hs
  have ha : ‖A‖ ^ 2 = defect X Y := residual_norm_sq X Y hX hY
  have hb : ‖B‖ ^ 2 = defect W Z := residual_norm_sq W Z hW hZ
  rw [ha, hb] at hs
  exact hs

def pairGap (μ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![μ + 1 - x ^ 2, μ * x; μ * x, μ - 1 + x ^ 2]

theorem pairGap_hermitian (μ x : ℝ) : (pairGap μ x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairGap]

theorem pairGap_quadratic (μ x : ℝ) (a : Fin 2 → ℝ) :
    a ⬝ᵥ (pairGap μ x *ᵥ a) =
      μ * ((a 0) ^ 2 + (a 1) ^ 2 + 2 * a 0 * a 1 * x) -
        (a 0 * x + a 1) ^ 2 + (a 0 + a 1 * x) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pairGap]
  ring

/-- The diagonal spectral constraints follow from a genuine Rayleigh bound
and the two nonedges, via a positive semidefinite 2 by 2 compression. -/
theorem defect_le_square_of_rayleigh (X Y Z W : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hXW : inner ℝ X W = 0) (hYW : inner ℝ Y W = 0)
    (μ : ℝ)
    (hbound : ∀ v : H, apexValue X Y Z W v ≤ μ * ‖v‖ ^ 2) :
    defect X Y ≤ μ ^ 2 := by
  let x := inner ℝ X Y
  have hM : (pairGap μ x).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pairGap_hermitian μ x)
    intro a
    let v := a 0 • X + a 1 • Y
    have hvX : inner ℝ v X = a 0 + a 1 * x := by
      simp [v, x, inner_add_left, inner_smul_left,
        hX, real_inner_comm X Y]
    have hvY : inner ℝ v Y = a 0 * x + a 1 := by
      simp [v, x, inner_add_left, inner_smul_left, hY]
    have hvW : inner ℝ v W = 0 := by
      simp [v, inner_add_left, inner_smul_left, hXW, hYW]
    have hvn : ‖v‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + 2 * a 0 * a 1 * x :=
      combined_norm_sq (a 0) (a 1) X Y hX hY
    have h := hbound v
    unfold apexValue at h
    rw [hvX, hvY, hvW, hvn] at h
    simp only [star_trivial, pairGap_quadratic]
    nlinarith [sq_nonneg (inner ℝ v Z)]
  have hd := hM.det_nonneg
  simp only [Matrix.det_fin_two, pairGap] at hd
  have hfactor : (μ + 1 - x ^ 2) * (μ - 1 + x ^ 2) - μ * x * (μ * x) =
      (1 - x ^ 2) * (μ ^ 2 - (1 - x ^ 2)) := by ring
  change 0 ≤ (μ + 1 - x ^ 2) * (μ - 1 + x ^ 2) - μ * x * (μ * x) at hd
  rw [hfactor] at hd
  have hn : 0 ≤ 1 - x ^ 2 := defect_nonneg X Y hX hY
  change 1 - x ^ 2 ≤ μ ^ 2
  rcases eq_or_lt_of_le hn with he | he
  · rw [← he]
    positivity
  · have hh := (mul_nonneg_iff_of_pos_left he).mp hd
    linarith

end

end UnifiedPSD.GemGramScalars
