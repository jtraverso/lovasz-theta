import GemPositiveRoot
import Mathlib.Tactic

/-!
# The positive gem root is the unique global scalar maximizer

A direct polynomial gap identity replaces the derivative sign argument.
The coefficient of the squared gap is strictly positive at a positive root
for every nonnegative competing parameter.
-/

namespace UnifiedPSD.GemRootMaximum

open GemAlgebra GemPolynomial GemPositiveRoot

noncomputable section

def gapCoefficient (r x : ℝ) : ℝ :=
  (r + 2) ^ 2 * x ^ 2 + (2 * r ^ 3 + 9 * r ^ 2 + 12 * r + 4) * x +
    2 * r ^ 4 + 13 * r ^ 3 + 20 * r ^ 2 + 12 * r

theorem gap_identity (r x : ℝ) (hr : r ≠ -2) (hx : x ≠ -2) :
    (r + 2) ^ 2 * (x + 2) ^ 2 * (gemH r - gemH x) =
      (x - r) ^ 2 * gapCoefficient r x + (x - r) * (r + 2) * gemP r := by
  have hr' : r + 2 ≠ 0 := by intro h; apply hr; linarith
  have hx' : x + 2 ≠ 0 := by intro h; apply hx; linarith
  unfold gemH gemP gapCoefficient
  field_simp
  ring

theorem gapCoefficient_pos (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    0 < gapCoefficient r x := by
  unfold gapCoefficient
  positivity

/-- No maximality hypothesis is needed: the root equation yields the global
maximum over the entire nonnegative half-line. -/
theorem root_global_maximum (r x : ℝ) (hr : 0 ≤ r) (hp : gemP r = 0) (hx : 0 ≤ x) :
    gemH x ≤ gemH r := by
  have hb := gemP_nonneg_root_bracket r hr hp
  have hrp : 0 < r := by linarith [hb.1]
  have hid := gap_identity r x (by linarith) (by linarith)
  rw [hp, mul_zero, add_zero] at hid
  have hd : 0 < (r + 2) ^ 2 * (x + 2) ^ 2 := by positivity
  have hnon : 0 ≤ (x - r) ^ 2 * gapCoefficient r x :=
    mul_nonneg (sq_nonneg _) (gapCoefficient_pos r x hrp hx).le
  have hgap : 0 ≤ gemH r - gemH x := by
    apply (mul_nonneg_iff_of_pos_left hd).mp
    rw [hid]
    exact hnon
  linarith

theorem root_maximum_equality (r x : ℝ) (hr : 0 ≤ r) (hp : gemP r = 0) (hx : 0 ≤ x) :
    gemH x = gemH r ↔ x = r := by
  constructor
  · intro he
    have hb := gemP_nonneg_root_bracket r hr hp
    have hrp : 0 < r := by linarith [hb.1]
    have hid := gap_identity r x (by linarith) (by linarith)
    rw [hp, mul_zero, add_zero, he, sub_self, mul_zero] at hid
    have hzero : (x - r) ^ 2 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_right (ne_of_gt (gapCoefficient_pos r x hrp hx))
    nlinarith
  · intro he
    rw [he]

end

end UnifiedPSD.GemRootMaximum
