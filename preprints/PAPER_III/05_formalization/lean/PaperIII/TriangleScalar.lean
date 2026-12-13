import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace PSDPowered

/-! Scalar certificates for the triangle oracle of Paper III, §7.1.
No result about graph block decomposition is assumed in this file. -/

def score (q s : ℝ) : ℝ := s + q * s^2

noncomputable def bestS (q l u : ℝ) : ℝ :=
  if 0 ≤ q then u else min u (max l (-1 / (2*q)))

theorem bestS_mem (q l u : ℝ) (hlu : l ≤ u) :
    l ≤ bestS q l u ∧ bestS q l u ≤ u := by
  unfold bestS
  split_ifs
  · exact ⟨hlu, le_rfl⟩
  · exact ⟨le_min hlu (le_max_left _ _), min_le_left _ _⟩

theorem score_mono_nonneg (q s u : ℝ)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hsu : s ≤ u) :
    score q s ≤ score q u := by
  have hu : 0 ≤ u := hs.trans hsu
  have h := mul_nonneg (sub_nonneg.mpr hsu) (add_nonneg hu hs)
  have h2 : s^2 ≤ u^2 := by nlinarith only [h]
  exact add_le_add hsu (mul_le_mul_of_nonneg_left h2 hq)

theorem score_center_diff (q s t : ℝ) (ht : 1+2*q*t=0) :
    score q s - score q t = q*(s-t)^2 := by
  unfold score
  calc
    s + q*s^2 - (t + q*t^2) =
      q*(s-t)^2 + (s-t)*(1+2*q*t) := by ring
    _ = q*(s-t)^2 := by rw [ht, mul_zero, add_zero]

theorem clamp_sq_dist (l u s t : ℝ) (hls : l ≤ s) (hsu : s ≤ u) :
    (min u (max l t)-t)^2 ≤ (s-t)^2 := by
  by_cases htl : t ≤ l
  · rw [max_eq_left htl, min_eq_right (hls.trans hsu)]
    have h := mul_nonneg (sub_nonneg.mpr hls)
      (show 0 ≤ s+l-2*t by linarith)
    nlinarith only [h]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge htl))]
    by_cases hut : u ≤ t
    · rw [min_eq_left hut]
      have h := mul_nonneg (sub_nonneg.mpr hsu)
        (show 0 ≤ 2*t-u-s by linarith)
      nlinarith only [h]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hut))]
      simpa using (sq_nonneg (s-t))

theorem bestS_max (q l u s : ℝ) (hl : 0 ≤ l) (hls : l ≤ s)
    (hsu : s ≤ u) : score q s ≤ score q (bestS q l u) := by
  unfold bestS
  split_ifs with hq
  · exact score_mono_nonneg q s u hq (hl.trans hls) hsu
  · have hneg : q < 0 := lt_of_not_ge hq
    let t : ℝ := -1 / (2*q)
    have ht : 1+2*q*t=0 := by
      dsimp [t]
      field_simp [ne_of_lt hneg]
      ring
    change score q s ≤ score q (min u (max l t))
    have hd := clamp_sq_dist l u s t hls hsu
    have hm := mul_le_mul_of_nonpos_left hd hneg.le
    rw [← score_center_diff q s t ht,
      ← score_center_diff q (min u (max l t)) t ht] at hm
    linarith only [hm]

theorem stationary_value (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    let s := -a*b/c
    s + c/(2*a*b)*(s^2-a^2-b^2) =
      -a*b/(2*c)-c*(a^2+b^2)/(2*a*b) := by
  dsimp
  field_simp [ha,hb,hc]
  ring

theorem affine_triangle_det (x y z : ℝ) :
    1+2*(2*x-1)*(2*y-1)*(2*z-1) -
      (2*x-1)^2-(2*y-1)^2-(2*z-1)^2 =
    4*(4*x*y*z-(x+y+z-1)^2) := by ring

theorem reconstructed_objective (a b c s t : ℝ) (hs : s ≠ 0)
    (hsq : s^2 = a^2+b^2+2*a*b*t) :
    a*((a+b*t)/s)+b*((b+a*t)/s)+c*t=s+c*t := by
  field_simp [hs]
  nlinarith only [hsq]

theorem reconstructed_det_zero (a b s t : ℝ) (hs : s ≠ 0)
    (hsq : s^2 = a^2+b^2+2*a*b*t) :
    let x := (a+b*t)/s
    let y := (b+a*t)/s
    1+2*x*y*t-x^2-y^2-t^2=0 := by
  dsimp
  have hR :
      (1+2*((a+b*t)/s)*((b+a*t)/s)*t -
        ((a+b*t)/s)^2-((b+a*t)/s)^2-t^2)*s^2 =
      (1-t^2)*(s^2-(a^2+b^2+2*a*b*t)) := by
    field_simp [hs]
    ring
  rw [← hsq, sub_self, mul_zero] at hR
  exact (mul_eq_zero.mp hR).resolve_right (pow_ne_zero 2 hs)

end PSDPowered

#print axioms PSDPowered.bestS_mem
#print axioms PSDPowered.score_mono_nonneg
#print axioms PSDPowered.score_center_diff
#print axioms PSDPowered.clamp_sq_dist
#print axioms PSDPowered.bestS_max
#print axioms PSDPowered.stationary_value
#print axioms PSDPowered.affine_triangle_det
#print axioms PSDPowered.reconstructed_objective
#print axioms PSDPowered.reconstructed_det_zero
