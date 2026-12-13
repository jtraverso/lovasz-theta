import DiagonalCouplingMaximum

/-! # An attained Rayleigh maximum and its exact matrix eigenvector -/

open scoped BigOperators
open Matrix

namespace UnifiedPSD.QuadraticMaximum

open DiagonalCouplingSupport DiagonalCouplingMaximum

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadratic (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

omit [DecidableEq ι] in
theorem quadratic_smul (A : Matrix ι ι ℝ) (v : ι → ℝ) (c : ℝ) :
    quadratic A (c • v) = c ^ 2 * quadratic A v := by
  simp only [quadratic, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem quadratic_normalized (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : 0 < normSq v) :
    quadratic A (fun i => v i / Real.sqrt (normSq v)) = quadratic A v / normSq v := by
  have he : (fun i => v i / Real.sqrt (normSq v)) = (Real.sqrt (normSq v))⁻¹ • v := by
    funext i
    simp [div_eq_mul_inv, mul_comm]
  rw [he, quadratic_smul, inv_pow, Real.sq_sqrt hv.le]
  ring

def gap (A : Matrix ι ι ℝ) (μ : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun _ => μ) - A

theorem gap_quadratic (A : Matrix ι ι ℝ) (μ : ℝ) (v : ι → ℝ) :
    quadratic (gap A μ) v = μ * normSq v - quadratic A v := by
  unfold quadratic gap
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, normSq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem bound_of_unit_max (A : Matrix ι ι ℝ) (μ : ℝ)
    (hm : ∀ v, normSq v = 1 → quadratic A v ≤ μ) (w : ι → ℝ) :
    quadratic A w ≤ μ * normSq w := by
  by_cases hw : w = 0
  · simp [hw, quadratic, normSq]
  · have hp := normSq_pos_of_ne_zero w hw
    have h := hm _ (normSq_normalized w hp)
    rw [quadratic_normalized A w hp] at h
    exact (div_le_iff₀ hp).mp h

theorem gap_posSemidef (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (μ : ℝ)
    (hm : ∀ v, normSq v = 1 → quadratic A v ≤ μ) : (gap A μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_diagonal (fun _ => μ)).sub hA)
  intro v
  simp only [star_trivial]
  change 0 ≤ quadratic (gap A μ) v
  rw [gap_quadratic]
  exact sub_nonneg.mpr (bound_of_unit_max A μ hm v)

theorem eigenvector_of_unit_max (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (v : ι → ℝ) (hv : normSq v = 1)
    (hm : ∀ w, normSq w = 1 → quadratic A w ≤ quadratic A v) :
    A *ᵥ v = quadratic A v • v := by
  have hg := gap_posSemidef A hA (quadratic A v) hm
  have hz : star v ⬝ᵥ (gap A (quadratic A v) *ᵥ v) = 0 := by
    simp only [star_trivial]
    change quadratic (gap A (quadratic A v)) v = 0
    rw [gap_quadratic, hv, mul_one, sub_self]
  have he := hg.dotProduct_mulVec_zero_iff.mp hz
  ext i
  have hi := congrFun he i
  simp only [gap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    Pi.zero_apply] at hi
  change (A *ᵥ v) i = quadratic A v * v i
  linarith

theorem exists_maximum [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ v : ι → ℝ, normSq v = 1 ∧
      (∀ w, quadratic A w ≤ quadratic A v * normSq w) ∧
      A *ᵥ v = quadratic A v • v := by
  let i : ι := Classical.choice inferInstance
  have hn : (unitVectors : Set (ι → ℝ)).Nonempty := ⟨coordinate i, normSq_coordinate i⟩
  have hc : Continuous (quadratic A) := by unfold quadratic Matrix.mulVec dotProduct; fun_prop
  obtain ⟨v, hv, hm⟩ := isCompact_unitVectors.exists_isMaxOn hn hc.continuousOn
  refine ⟨v, hv, bound_of_unit_max A (quadratic A v) (fun w hw => hm hw), ?_⟩
  exact eigenvector_of_unit_max A hA v hv (fun w hw => hm hw)

end

end UnifiedPSD.QuadraticMaximum
