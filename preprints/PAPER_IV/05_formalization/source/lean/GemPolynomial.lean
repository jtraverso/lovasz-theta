import UnifiedPSD.GemAlgebra
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/-!
# Additive gem polynomial and irrationality certificate

This module imports, and does not modify, the frozen scalar gem development.
The conclusions concern scalar quantities satisfying the displayed equations
and inequalities. The matrix-to-scalar reduction and attainment of the graph
optimum are not asserted here.
-/

namespace UnifiedPSD.GemPolynomial

open UnifiedPSD.GemAlgebra
open Polynomial

noncomputable def gemP (l : ℝ) : ℝ :=
  2 * l ^ 4 + 9 * l ^ 3 + 6 * l ^ 2 + 4 * l - 8

noncomputable def gemQ (v : ℝ) : ℝ :=
  4 * v ^ 4 + 171 * v ^ 3 - 1367 * v ^ 2 + 3684 * v - 3436

noncomputable def gemJ (l : ℝ) : ℝ :=
  l ^ 8 - 5 * l ^ 7 - 26 * l ^ 6 - 33 * l ^ 5 +
    43 * l ^ 4 + 84 * l ^ 3 - 156 * l ^ 2 - 496 * l - 416

/-- Exact elimination identity, with its sole denominator condition explicit. -/
theorem gem_polynomial_identity (l : ℝ) (hl : l ≠ -2) :
    (l + 2) ^ 8 * gemQ (gemH l) = gemP l ^ 2 * gemJ l := by
  have hd : l + 2 ≠ 0 := by
    intro h
    apply hl
    linarith
  unfold gemQ gemH gemP gemJ
  field_simp
  ring

/-- A scalar zero of `gemP` produces a scalar zero of `gemQ`. -/
theorem gemQ_gemH_eq_zero (l : ℝ) (hl : l ≠ -2) (hp : gemP l = 0) :
    gemQ (gemH l) = 0 := by
  have hd : (l + 2) ^ 8 ≠ 0 := pow_ne_zero _ (by
    intro h
    apply hl
    linarith)
  have hi := gem_polynomial_identity l hl
  rw [hp, zero_pow (by decide), zero_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left hd

/-- The monic polynomial satisfied by `4 * v` when `gemQ v = 0`.
Using the integral-root theorem avoids any irreducibility or root oracle. -/
noncomputable def gemScaledQ : ℤ[X] :=
  X ^ 4 + C 171 * X ^ 3 - C 5468 * X ^ 2 + C 58944 * X - C 219904

theorem gemScaledQ_monic : gemScaledQ.Monic := by
  unfold gemScaledQ
  monicity!

/-- Every rational root of `gemQ` has integral fourfold multiple. -/
theorem gemQ_rat_four_mul_integer (r : ℚ) (hr : gemQ (r : ℝ) = 0) :
    ∃ z : ℤ, (4 : ℝ) * (r : ℝ) = z := by
  have hrq : 4 * r ^ 4 + 171 * r ^ 3 - 1367 * r ^ 2 + 3684 * r - 3436 = 0 := by
    unfold gemQ at hr
    exact_mod_cast hr
  have hs : aeval (4 * r) gemScaledQ = 0 := by
    calc
      aeval (4 * r) gemScaledQ =
          64 * (4 * r ^ 4 + 171 * r ^ 3 - 1367 * r ^ 2 + 3684 * r - 3436) := by
        simp [gemScaledQ, aeval_def]
        ring
      _ = 0 := by rw [hrq]; norm_num
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic gemScaledQ_monic hs
  refine ⟨z, ?_⟩
  exact_mod_cast hz

/-- Any real root of `gemQ` strictly between `9/4` and `5/2` is irrational. -/
theorem gemQ_root_irrational (v : ℝ) (hv : gemQ v = 0)
    (hlo : 9 / 4 < v) (hhi : v < 5 / 2) : Irrational v := by
  rintro ⟨r, rfl⟩
  obtain ⟨z, hz⟩ := gemQ_rat_four_mul_integer r hv
  have hzlo : (9 : ℝ) < z := by linarith
  have hzhi : (z : ℝ) < 10 := by linarith
  have hzlo' : (9 : ℤ) < z := by exact_mod_cast hzlo
  have hzhi' : z < (10 : ℤ) := by exact_mod_cast hzhi
  omega

/-- Conditional scalar endpoint: a stationary-polynomial root with the stated
value bracket has irrational `gemH` value. No spectral identification is assumed. -/
theorem gemH_irrational_of_stationary_and_interval (l : ℝ)
    (hl : l ≠ -2) (hp : gemP l = 0)
    (hlo : 9 / 4 < gemH l) (hhi : gemH l < 5 / 2) : Irrational (gemH l) := by
  exact gemQ_root_irrational (gemH l) (gemQ_gemH_eq_zero l hl hp) hlo hhi

/-- Existing scalar upper-bound certificate supplies the upper interval endpoint. -/
theorem gemH_irrational_of_nonneg_stationary_lower (l : ℝ)
    (hl : 0 ≤ l) (hp : gemP l = 0) (hlo : 9 / 4 < gemH l) :
    Irrational (gemH l) := by
  apply gemH_irrational_of_stationary_and_interval l (by linarith) hp hlo
  exact gemH_lt_five_halves l hl

/-- A scalar endpoint represented by a nonnegative zero of `gemP` is irrational
as soon as it dominates the already certified rational witness. These are
explicit scalar hypotheses, not a formalized assertion about a graph optimum. -/
theorem gem_scalar_endpoint_irrational (v l : ℝ) (hl : 0 ≤ l)
    (hp : gemP l = 0) (hv : v = gemH l) (hw : gemH (2 / 3) ≤ v) :
    Irrational v := by
  subst v
  apply gemH_irrational_of_nonneg_stationary_lower l hl hp
  exact lt_of_lt_of_le gem_lower_witness_gt_nine_quarters hw

end UnifiedPSD.GemPolynomial

#print axioms UnifiedPSD.GemPolynomial.gem_polynomial_identity
#print axioms UnifiedPSD.GemPolynomial.gemQ_gemH_eq_zero
#print axioms UnifiedPSD.GemPolynomial.gemScaledQ_monic
#print axioms UnifiedPSD.GemPolynomial.gemQ_rat_four_mul_integer
#print axioms UnifiedPSD.GemPolynomial.gemQ_root_irrational
#print axioms UnifiedPSD.GemPolynomial.gemH_irrational_of_stationary_and_interval
#print axioms UnifiedPSD.GemPolynomial.gemH_irrational_of_nonneg_stationary_lower
#print axioms UnifiedPSD.GemPolynomial.gem_scalar_endpoint_irrational
