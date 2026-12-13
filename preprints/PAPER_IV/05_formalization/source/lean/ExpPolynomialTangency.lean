import Poisson.LindemannBasic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.Derivative

/-! An exponential cannot have a nonzero tangency with an algebraic polynomial
when its nonzero exponential rate is algebraic. -/

namespace UnifiedPSD.ExpPolynomialTangency

open Polynomial

noncomputable section

abbrev RealAlgebraic := algebraicClosure ℚ ℝ

theorem real_exp_transcendental {x : ℝ} (hx : x ≠ 0) (ha : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.exp x) := by
  intro he
  have toComplex {y : ℝ} (hy : IsAlgebraic ℚ y) : IsAlgebraic ℤ (y : ℂ) := by
    have hy' := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hy
    simpa only [Complex.coe_algebraMap] using hy'.algebraMap (A := ℂ)
  exact Complex.transcendental_exp (Complex.ofReal_ne_zero.mpr hx) (toComplex ha)
    (by simpa only [Complex.ofReal_exp] using toComplex he)

theorem derivative_sub_rate_ne_zero (P : Polynomial RealAlgebraic) (hP : P ≠ 0)
    (a : RealAlgebraic) (ha : a ≠ 0) : P.derivative - C a * P ≠ 0 := by
  intro h
  have hc := congrArg (fun Q : Polynomial RealAlgebraic => Q.coeff P.natDegree)
    (sub_eq_zero.mp h)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul,
    coeff_C_mul, coeff_natDegree] at hc
  exact (mul_ne_zero ha (leadingCoeff_ne_zero.mpr hP)) hc.symm

theorem algebraic_of_polynomial_relation (P : Polynomial RealAlgebraic) (hP : P ≠ 0)
    (x : ℝ) (hx : P.eval₂ (algebraMap RealAlgebraic ℝ) x = 0) : IsAlgebraic ℚ x := by
  have h : IsAlgebraic RealAlgebraic x := ⟨P, hP, by simpa [aeval_def] using hx⟩
  exact (isIntegral_trans (R := ℚ) x h.isIntegral).isAlgebraic

theorem algebraic_eval (P : Polynomial RealAlgebraic) (x : ℝ) (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (P.eval₂ (algebraMap RealAlgebraic ℝ) x) := by
  let b : RealAlgebraic := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have he : P.eval₂ (algebraMap RealAlgebraic ℝ) x = ((P.eval b : RealAlgebraic) : ℝ) :=
    P.eval₂_at_apply (algebraMap RealAlgebraic ℝ) b
  rw [he]
  exact mem_algebraicClosure_iff.mp (P.eval b).property

/-- A genuine nonzero exponential tangency forces some parameter or polynomial
coefficient outside the real algebraic numbers. -/
theorem no_nonzero_tangency (P : Polynomial RealAlgebraic) (a : RealAlgebraic)
    (ha : a ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (hv : P.eval₂ (algebraMap RealAlgebraic ℝ) x = Real.exp ((a : ℝ) * x))
    (hd : P.derivative.eval₂ (algebraMap RealAlgebraic ℝ) x =
      (a : ℝ) * Real.exp ((a : ℝ) * x)) : False := by
  have hP : P ≠ 0 := by
    intro h
    rw [h, eval₂_zero] at hv
    exact (Real.exp_pos _).ne hv
  have hrel : (P.derivative - C a * P).eval₂ (algebraMap RealAlgebraic ℝ) x = 0 := by
    rw [eval₂_sub, eval₂_mul, eval₂_C, hd, hv]
    change (a : ℝ) * Real.exp ((a : ℝ) * x) - (a : ℝ) * Real.exp ((a : ℝ) * x) = 0
    ring
  have hxa := algebraic_of_polynomial_relation _ (derivative_sub_rate_ne_zero P hP a ha) x hrel
  have haa : IsAlgebraic ℚ (a : ℝ) := mem_algebraicClosure_iff.mp a.property
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  apply real_exp_transcendental (mul_ne_zero har hx) (haa.mul hxa)
  rw [← hv]
  exact algebraic_eval P x hxa

end

end UnifiedPSD.ExpPolynomialTangency
