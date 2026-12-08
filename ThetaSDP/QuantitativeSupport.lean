module

public import ThetaSDP.StrongDuality

/-! Quantitative support bounds on finite coordinate boxes. -/

@[expose] public section
noncomputable section
open Finset Set
open scoped BigOperators

namespace ThetaSDP

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Expand a functional on a finite real coordinate space. -/
theorem functional_coordinate_eval
    (f : StrongDual ℝ ((I → ℝ) × ℝ)) (u : I → ℝ) :
    f (u,0) = ∑ i, f (Pi.single i (1:ℝ),0) * u i := by
  classical
  let ell : (I → ℝ) →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ (I → ℝ) ℝ)
  have hu : u = ∑ i : I, u i • Pi.single i (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change ell u = _
  conv_lhs => rw [hu]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change u i * f (Pi.single i (1:ℝ),0) = f (Pi.single i (1:ℝ),0) * u i
  ring

/-- The box support inequality bounds the l1 norm of the normalized
coordinate multiplier. The radius includes its boundary. -/
theorem normalized_support_l1_bound
    (f : StrongDual ℝ ((I → ℝ) × ℝ)) (δ p : ℝ)
    (hδ : 0 < δ) (hβ : 0 < f (0,1))
    (hbox : ∀ u : I → ℝ, (∀ i, |u i| ≤ δ) → f (u,0) ≤ f (0,p)) :
    (∑ i, |f (Pi.single i (1:ℝ),0) / f (0,1)|) ≤ p/δ := by
  classical
  let β := f (0,1)
  let a (i : I) := f (Pi.single i (1:ℝ),0)
  let u : I → ℝ := fun i => if 0 ≤ a i then δ else -δ
  have hu (i : I) : |u i| ≤ δ := by
    by_cases h : 0 ≤ a i <;> simp [u,h,abs_of_pos hδ]
  have he (i : I) : a i * u i = δ * |a i| := by
    by_cases h : 0 ≤ a i
    · simp [u,h,abs_of_nonneg h,mul_comm]
    · simp [u,h,abs_of_neg (lt_of_not_ge h),mul_comm]
  have h := hbox u hu
  rw [functional_coordinate_eval f u,functional_split f 0 p] at h
  have hzero : f (0,(0:ℝ)) = 0 := map_zero f
  rw [hzero,zero_add] at h
  change (∑ i, a i * u i) ≤ p*β at h
  simp_rw [he,← Finset.mul_sum] at h
  have hβ' : 0 < β := hβ
  have hsum : (∑ i, |a i / β|) = (∑ i, |a i|)/β := by
    simp_rw [abs_div,abs_of_pos hβ',div_eq_mul_inv,← Finset.sum_mul]
  change (∑ i, |a i / β|) ≤ p/δ
  rw [hsum]
  apply (le_div_iff₀ hδ).mpr
  have hnorm : ((∑ i, |a i|)/β) * β = ∑ i, |a i| :=
    div_mul_cancel₀ _ hβ'.ne'
  apply le_of_mul_le_mul_right _ hβ'
  calc
    ((∑ i, |a i|)/β) * δ * β = δ * ((∑ i, |a i|)/β * β) := by ring
    _ = δ * ∑ i, |a i| := by rw [hnorm]
    _ ≤ p*β := h

end ThetaSDP

