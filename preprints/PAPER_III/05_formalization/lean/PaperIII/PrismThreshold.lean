import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar estimate for rounding the two prisms in Appendix A of Paper III.
The parameter h specifies the positive square root of two algebraically. -/

namespace PSDPowered

/-- The quadratic form governing the loss of a palette coordinate is
bounded by a rational multiple of the total loss. -/
theorem prism_weighted_bound (a b h : ℝ) (hh : 0 ≤ h) (hsq : h ^ 2 = 2) :
    ((1 + h) * a + h * b) ^ 2 + a ^ 2 ≤
      (8126 / 945 : ℝ) * (a ^ 2 + b ^ 2) := by
  have hupper : h ≤ 99 / 70 := by
    nlinarith only [sq_nonneg (h - 7 / 5), hsq]
  have hyoung : 2 * a * b ≤ (14 / 27 : ℝ) * a ^ 2 + (27 / 14 : ℝ) * b ^ 2 := by
    nlinarith only [sq_nonneg (14 * a - 27 * b)]
  have hleft : (4 + 2 * h) + (14 / 27 : ℝ) * (2 + h) ≤ 8126 / 945 := by
    linarith only [hupper]
  have hright : 2 + (27 / 14 : ℝ) * (2 + h) ≤ 8126 / 945 := by
    linarith only [hupper]
  have hcross := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ 2 + h by linarith only [hh])
  have hleft' := mul_le_mul_of_nonneg_right hleft (sq_nonneg a)
  have hright' := mul_le_mul_of_nonneg_right hright (sq_nonneg b)
  calc
    _ = (h ^ 2 + 2 * h + 2) * a ^ 2 + (h ^ 2 + h) * (2 * a * b) +
      h ^ 2 * b ^ 2 := by ring
    _ = (4 + 2 * h) * a ^ 2 + (2 + h) * (2 * a * b) + 2 * b ^ 2 := by rw [hsq]; ring
    _ ≤ _ := by linarith only [hcross, hleft', hright']

/-- Total loss at most 5/43 gives the strict inequality needed for rounding,
including at the endpoint. -/
theorem prism_threshold (a b h : ℝ) (hh : 0 ≤ h) (hsq : h ^ 2 = 2)
    (hloss : a ^ 2 + b ^ 2 ≤ 5 / 43) :
    ((1 + h) * a + h * b) ^ 2 < 1 - a ^ 2 := by
  linarith only [prism_weighted_bound a b h hh hsq, hloss]

end PSDPowered

#print axioms PSDPowered.prism_weighted_bound
#print axioms PSDPowered.prism_threshold
