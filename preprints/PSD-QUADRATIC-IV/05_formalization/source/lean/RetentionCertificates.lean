import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Polynomial certificates used by the pentagon and width-two proofs

These are scalar implications with every domain condition explicit. They do
not replace the finite-law criterion, the Gram reductions, or graph locality.
-/

namespace UnifiedPSD.RetentionCertificates

theorem c5_corner_margin_identity (b c : ℝ) :
    1 - 3 * b * c = (1 : ℝ) / 4 + (3 : ℝ) / 4 * (b - c) ^ 2 +
      (3 : ℝ) / 4 * (1 - b - c) * (1 + b + c) := by ring

theorem c5_corner_margin (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : b + c ≤ 1) : (1 : ℝ) / 4 ≤ 1 - 3 * b * c := by
  have hprod : 0 ≤ (1 - b - c) * (1 + b + c) := by
    apply mul_nonneg <;> linarith
  nlinarith [c5_corner_margin_identity b c, sq_nonneg (b - c)]

theorem c5_four_edge_numerator (a b c d : ℝ) :
    (1 - b - c) * ((1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d) =
      ((1 - b - c) - a * (1 - c)) * ((1 - b - c) - d * (1 - b)) +
        c * a * ((1 - b - c) - d * (1 - b)) +
        b * d * ((1 - b - c) - a * (1 - c)) + a * d * (1 - 3 * b * c) := by ring

/-- Positive x=1-b-c case, using the exact numerator identity. -/
theorem c5_four_edge_nonneg_of_pos (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 < 1 - b - c)
    (hu : 0 ≤ (1 - b - c) - a * (1 - c))
    (hv : 0 ≤ (1 - b - c) - d * (1 - b)) :
    0 ≤ (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d := by
  have hmargin : 0 ≤ 1 - 3 * b * c :=
    (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (c5_corner_margin b c hb hc (by linarith))
  have hprod : 0 ≤ (1 - b - c) *
      ((1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d) := by
    rw [c5_four_edge_numerator]
    positivity
  exact (mul_le_mul_iff_right₀ hx).mp (by simpa using hprod)

/-- The boundary x=0 is retained, not discharged by division. -/
theorem c5_four_edge_nonneg_of_zero (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 1 - b - c = 0)
    (hu : 0 ≤ (1 - b - c) - a * (1 - c))
    (hv : 0 ≤ (1 - b - c) - d * (1 - b)) :
    0 ≤ (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d := by
  have hs : b + c = 1 := by linarith
  have has := congrArg (fun s : ℝ => a * s) hs
  have hds := congrArg (fun s : ℝ => d * s) hs
  have hab : a * b = 0 := by nlinarith [mul_nonneg ha hb]
  have hdc : d * c = 0 := by nlinarith [mul_nonneg hd hc]
  have heq : (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d =
      a * c + d * b + 2 * a * d := by nlinarith only [hx, has, hds, hab, hdc]
  rw [heq]
  positivity

theorem c5_four_edge_nonneg (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ 1 - b - c)
    (hu : 0 ≤ (1 - b - c) - a * (1 - c))
    (hv : 0 ≤ (1 - b - c) - d * (1 - b)) :
    0 ≤ (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · exact c5_four_edge_nonneg_of_zero a b c d ha hb hc hd hzero.symm hu hv
  · exact c5_four_edge_nonneg_of_pos a b c d ha hb hc hd hpos hu hv

def pentagonSlack (a b c d e : ℝ) : ℝ :=
  1 - (a + b + c + d + e) + 2 * (a * c + a * d + b * d + b * e + c * e)

theorem c5_full_support_sos (a b c d e : ℝ) :
    pentagonSlack a b c d e =
      (a + b + c + d + e - 1) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) +
        ((a + b) * ((1 : ℝ) / 2 - a - b) +
         (b + c) * ((1 : ℝ) / 2 - b - c) +
         (c + d) * ((1 : ℝ) / 2 - c - d) +
         (d + e) * ((1 : ℝ) / 2 - d - e) +
         (e + a) * ((1 : ℝ) / 2 - e - a)) := by
  unfold pentagonSlack
  ring

theorem c5_full_support_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a + b ≤ 1 / 2) (hbc : b + c ≤ 1 / 2) (hcd : c + d ≤ 1 / 2)
    (hde : d + e ≤ 1 / 2) (hea : e + a ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  have hab' : 0 ≤ (1 : ℝ) / 2 - a - b := by linarith
  have hbc' : 0 ≤ (1 : ℝ) / 2 - b - c := by linarith
  have hcd' : 0 ≤ (1 : ℝ) / 2 - c - d := by linarith
  have hde' : 0 ≤ (1 : ℝ) / 2 - d - e := by linarith
  have hea' : 0 ≤ (1 : ℝ) / 2 - e - a := by linarith
  rw [c5_full_support_sos]
  positivity

theorem k2m_three_column_identity (a b u v : ℝ) :
    1 - (a + u) - (b + v) + 2 * (a + u) * (b + v) - 2 * a * b =
      (1 - a - u) * (1 - b - v) + (a + u) * v + (u - a) * b := by ring

theorem k2m_three_column_nonneg (a b u v : ℝ)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hA : 0 ≤ a + u)
    (hcapA : a + u ≤ 1) (hcapB : b + v ≤ 1) (hu : a ≤ u) :
    0 ≤ 1 - (a + u) - (b + v) + 2 * (a + u) * (b + v) - 2 * a * b := by
  have hx : 0 ≤ 1 - a - u := by linarith
  have hy : 0 ≤ 1 - b - v := by linarith
  have hz : 0 ≤ u - a := by linarith
  rw [k2m_three_column_identity]
  positivity

/-- Exact Bernstein expansion of the pentagon slack on the half cube. -/
theorem c5_half_cube_identity (a b c d e : ℝ) :
    pentagonSlack a b c d e =
      (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) * (1 - 2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) * (2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (1 - 2 * b) * (2 * c) * (1 - 2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (1 - 2 * b) * (2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (1 - 2 * c) * (1 - 2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (1 - 2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (1 - 2 * c) * (2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (1 - 2 * c) * (2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (1 - 2 * a) * (2 * b) * (2 * c) * (2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (1 - 2 * c) * (1 - 2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (1 - 2 * c) * (2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (2 * c) * (1 - 2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (2 * c) * (2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (1 - 2 * b) * (2 * c) * (2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (2 * b) * (1 - 2 * c) * (2 * d) * (1 - 2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (2 * b) * (1 - 2 * c) * (2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (2 * b) * (2 * c) * (1 - 2 * d) * (2 * e) +
      ((1 : ℝ) / 2) * (2 * a) * (2 * b) * (2 * c) * (2 * d) * (1 - 2 * e) +
      (2 * a) * (2 * b) * (2 * c) * (2 * d) * (2 * e) := by
  unfold pentagonSlack
  ring

/-- This stronger scalar certificate needs only five independent half-box bounds. -/
theorem c5_half_cube_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1 / 2) (hb1 : b ≤ 1 / 2) (hc1 : c ≤ 1 / 2)
    (hd1 : d ≤ 1 / 2) (he1 : e ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  have ha' : 0 ≤ 1 - 2 * a := by linarith
  have hb' : 0 ≤ 1 - 2 * b := by linarith
  have hc' : 0 ≤ 1 - 2 * c := by linarith
  have hd' : 0 ≤ 1 - 2 * d := by linarith
  have he' : 0 ≤ 1 - 2 * e := by linarith
  rw [c5_half_cube_identity]
  positivity

end UnifiedPSD.RetentionCertificates
