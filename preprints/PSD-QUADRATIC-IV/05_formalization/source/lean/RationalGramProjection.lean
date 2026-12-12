import RationalLinearDescent
import UnifiedPSD.GramSplit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A rational formula for the diagonal mass of a Gram projection

The coefficient vector solving the normal equations is produced from the
given rational Gram data. The resulting mass is exactly bᵀu, including
singular Gram matrices. No rationality assumption is placed on the vectors.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalGramProjection

open GramSplit RationalLinearDescent

noncomputable section

variable {I H : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_rational_projection (U : I → H) (x : H)
    (A : Matrix I I ℚ) (b : I → ℚ)
    (hA : ∀ i j, inner ℝ (U j) (U i) = (A i j : ℝ))
    (hb : ∀ i, inner ℝ x (U i) = (b i : ℝ)) :
    ∃ v : I → ℚ,
      (∀ i, ∑ j, A i j * v j = b i) ∧
      cutProjection U x = ∑ i, (v i : ℝ) • U i ∧
      ‖cutProjection U x‖ ^ 2 = ((∑ i, b i * v i : ℚ) : ℝ) := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (cutProjection_mem_span U x)
  have hnormal : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ) := by
    intro i
    calc
      ∑ j, (A i j : ℝ) * u j = inner ℝ (∑ j, u j • U j) (U i) := by
        simp [sum_inner, real_inner_smul_left, hA, mul_comm]
      _ = inner ℝ (cutProjection U x) (U i) := by rw [hu]
      _ = (b i : ℝ) := (cutProjection_inner_left U x i).trans (hb i)
  obtain ⟨v, hv⟩ := exists_rational_solution A b u hnormal
  let p : H := ∑ i, (v i : ℝ) • U i
  have hp : p ∈ familySpan U :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i => (v i : ℝ), rfl⟩
  have hpinner : ∀ i, inner ℝ p (U i) = (b i : ℝ) := by
    intro i
    calc
      inner ℝ p (U i) = ∑ j, (A i j : ℝ) * (v j : ℝ) := by
        simp [p, sum_inner, real_inner_smul_left, hA, mul_comm]
      _ = (b i : ℝ) := by exact_mod_cast hv i
  have heq : cutProjection U x = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    intro w hw
    rw [real_inner_comm]
    apply inner_eq_zero_of_mem_familySpan U (x - p) _ hw
    intro i
    rw [real_inner_comm, inner_sub_left, hb i, hpinner i, sub_self]
  refine ⟨v, hv, heq, ?_⟩
  calc
    ‖cutProjection U x‖ ^ 2 = inner ℝ p p := by
      rw [heq, real_inner_self_eq_norm_sq]
    _ = ∑ i, (v i : ℝ) * (b i : ℝ) := by
      change inner ℝ (∑ i, (v i : ℝ) • U i) p = _
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left, real_inner_comm, hpinner i]
    _ = ((∑ i, b i * v i : ℚ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      ring

end

end UnifiedPSD.RationalGramProjection
