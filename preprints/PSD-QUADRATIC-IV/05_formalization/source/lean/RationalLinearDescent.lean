import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rational solvability of rational linear systems

A solution over the reals descends to one over the rationals. The proof
uses a rational-linear retraction of the field inclusion. This establishes
exact solvability; it is not an implementation of Gaussian elimination.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalLinearDescent

noncomputable section

def ratInclusion : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ

theorem ratInclusion_injective : Function.Injective ratInclusion := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

theorem exists_rat_retraction :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, f (q : ℝ) = q := by
  obtain ⟨f, hf⟩ := ratInclusion.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ratInclusion_injective)
  refine ⟨f, ?_⟩
  intro q
  have h := LinearMap.congr_fun hf q
  exact h

variable {I J : Type*} [Fintype J]

/-- The coefficients and right-hand side, but not the real solution, are
rational. A rational solution is a conclusion of the theorem. -/
theorem exists_rational_solution (A : Matrix I J ℚ) (b : I → ℚ)
    (u : J → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ)) :
    ∃ v : J → ℚ, ∀ i, ∑ j, A i j * v j = b i := by
  obtain ⟨f, hf⟩ := exists_rat_retraction
  refine ⟨fun j => f (u j), ?_⟩
  intro i
  have h := congrArg f (hu i)
  rw [map_sum, hf] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  have hs := f.map_smul (A i j) (u j)
  simpa only [Rat.smul_def, smul_eq_mul] using hs.symm

end

end UnifiedPSD.RationalLinearDescent
