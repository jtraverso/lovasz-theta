import TriangleScalar
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# A rational maximizer of the one-variable triangle support function

The square-root parameter is optimized by a quadratic on an interval with
rational endpoints. This module proves the global bound, including endpoint
maxima; no stationary-point or candidate-list assumption is an input.
-/

namespace UnifiedPSD.TriangleSupportScalar

open TriangleScalar

noncomputable section

def lower (a b : ℝ) : ℝ := abs (|a| - |b|)
def upper (a b : ℝ) : ℝ := |a| + |b|
def radicand (a b t : ℝ) : ℝ := a ^ 2 + b ^ 2 + 2 * a * b * t

theorem lower_nonneg (a b : ℝ) : 0 ≤ lower a b := abs_nonneg _

theorem lower_le_upper (a b : ℝ) : lower a b ≤ upper a b := by
  apply abs_le.mpr
  constructor <;> dsimp [upper] <;> linarith [abs_nonneg a, abs_nonneg b]

theorem lower_sq (a b : ℝ) : (lower a b) ^ 2 = a ^ 2 + b ^ 2 - 2 * |a * b| := by
  dsimp [lower]
  rw [sq_abs, abs_mul]
  nlinarith [sq_abs a, sq_abs b]

theorem upper_sq (a b : ℝ) : (upper a b) ^ 2 = a ^ 2 + b ^ 2 + 2 * |a * b| := by
  dsimp [upper]
  rw [abs_mul]
  nlinarith [sq_abs a, sq_abs b]

theorem radicand_bounds (a b t : ℝ) (ht : t ∈ Set.Icc (-1) 1) :
    (lower a b) ^ 2 ≤ radicand a b t ∧
      radicand a b t ≤ (upper a b) ^ 2 := by
  have hm : |a * b * t| ≤ |a * b| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg (a * b))).trans_eq
      (mul_one _)
  rw [lower_sq, upper_sq]
  rcases abs_le.mp hm with ⟨hl, hu⟩
  constructor <;> dsimp [radicand] <;> nlinarith

theorem sqrt_radicand_mem (a b t : ℝ) (ht : t ∈ Set.Icc (-1) 1) :
    Real.sqrt (radicand a b t) ∈ Set.Icc (lower a b) (upper a b) := by
  obtain ⟨hl, hu⟩ := radicand_bounds a b t ht
  have hr : 0 ≤ radicand a b t := (sq_nonneg _).trans hl
  have he := Real.sq_sqrt hr
  have hn := Real.sqrt_nonneg (radicand a b t)
  have hl0 := lower_nonneg a b
  have hu0 := hl0.trans (lower_le_upper a b)
  constructor <;> nlinarith

theorem parameter_mem (a b s : ℝ) (hab : a * b ≠ 0)
    (hs : s ∈ Set.Icc (lower a b) (upper a b)) :
    (s ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) ∈ Set.Icc (-1) 1 := by
  have hs0 : 0 ≤ s := (lower_nonneg a b).trans hs.1
  have hls : (lower a b) ^ 2 ≤ s ^ 2 := by nlinarith [lower_nonneg a b, hs.1]
  have hsu : s ^ 2 ≤ (upper a b) ^ 2 := by nlinarith [hs.2]
  rw [lower_sq] at hls
  rw [upper_sq] at hsu
  rcases lt_or_gt_of_ne hab with habn | habp
  · have hd : 2 * a * b < 0 := by nlinarith
    rw [abs_of_neg habn] at hls hsu
    constructor
    · rw [le_div_iff_of_neg hd]
      nlinarith
    · rw [div_le_iff_of_neg hd]
      nlinarith
  · have hd : 0 < 2 * a * b := by nlinarith
    rw [abs_of_pos habp] at hls hsu
    constructor
    · rw [le_div_iff₀ hd]
      nlinarith
    · rw [div_le_iff₀ hd]
      nlinarith

theorem parameter_identity (a b s : ℝ) (hab : a * b ≠ 0) :
    radicand a b ((s ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)) = s ^ 2 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  dsimp [radicand]
  field_simp
  ring

def bestRationalRadius (a b c : ℚ) : ℚ :=
  let q := c / (2 * a * b)
  let l := abs (|a| - |b|)
  let u := |a| + |b|
  if 0 ≤ q then u else min u (max l (-1 / (2 * q)))

theorem cast_bestRationalRadius (a b c : ℚ) :
    (bestRationalRadius a b c : ℝ) =
      bestS ((c : ℝ) / (2 * a * b)) (lower a b) (upper a b) := by
  by_cases hq : 0 ≤ c / (2 * a * b)
  · have hq' : (0 : ℝ) ≤ (c : ℝ) / (2 * a * b) := by exact_mod_cast hq
    simp [bestRationalRadius, bestS, upper, hq, hq']
  · have hq' : ¬ (0 : ℝ) ≤ (c : ℝ) / (2 * a * b) := by exact_mod_cast hq
    simp [bestRationalRadius, bestS, lower, upper, hq, hq']

def bestRationalParameter (a b c : ℚ) : ℚ :=
  ((bestRationalRadius a b c) ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)

def bestRationalValue (a b c : ℚ) : ℚ :=
  bestRationalRadius a b c + c * bestRationalParameter a b c

theorem rational_scalar_maximum (a b c : ℚ) (hab : a * b ≠ 0) :
    let s : ℝ := bestRationalRadius a b c
    let t : ℝ := bestRationalParameter a b c
    let H : ℝ := bestRationalValue a b c
    0 ≤ s ∧ t ∈ Set.Icc (-1) 1 ∧
      s ^ 2 = radicand a b t ∧ H = s + c * t ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        Real.sqrt (radicand a b z) + c * z ≤ H := by
  dsimp only
  let q : ℝ := (c : ℝ) / (2 * a * b)
  let s : ℝ := bestRationalRadius a b c
  have hab' : (a : ℝ) * b ≠ 0 := by exact_mod_cast hab
  have ha : (a : ℝ) ≠ 0 := left_ne_zero_of_mul hab'
  have hb : (b : ℝ) ≠ 0 := right_ne_zero_of_mul hab'
  have hs : s ∈ Set.Icc (lower a b) (upper a b) := by
    rw [show s = bestS q (lower a b) (upper a b) from cast_bestRationalRadius a b c]
    exact bestS_mem q _ _ (lower_le_upper a b)
  have hs0 : 0 ≤ s := (lower_nonneg a b).trans hs.1
  have ht : (bestRationalParameter a b c : ℝ) =
      (s ^ 2 - (a : ℝ) ^ 2 - (b : ℝ) ^ 2) / (2 * a * b) := by
    simp [bestRationalParameter, s]
  have hH : (bestRationalValue a b c : ℝ) =
      s + c * (bestRationalParameter a b c : ℝ) := by
    simp [bestRationalValue, s]
  refine ⟨hs0, ht ▸ parameter_mem a b s hab' hs, ?_, hH, ?_⟩
  · rw [ht]
    exact (parameter_identity a b s hab').symm
  · intro z hz
    let w := Real.sqrt (radicand a b z)
    have hw := sqrt_radicand_mem a b z hz
    have hrad : 0 ≤ radicand a b z := by
      exact (sq_nonneg _).trans (radicand_bounds a b z hz).1
    have hwsq : w ^ 2 = radicand a b z := Real.sq_sqrt hrad
    have hm := bestS_max q (lower a b) (upper a b) w
      (lower_nonneg a b) hw.1 hw.2
    rw [← cast_bestRationalRadius a b c] at hm
    have hzw : q * (w ^ 2 - (a : ℝ) ^ 2 - (b : ℝ) ^ 2) = c * z := by
      rw [hwsq]
      dsimp [q, radicand]
      field_simp
      ring
    have hst : q * (s ^ 2 - (a : ℝ) ^ 2 - (b : ℝ) ^ 2) =
        c * (bestRationalParameter a b c : ℝ) := by
      rw [ht]
      dsimp [q]
      ring
    dsimp [score] at hm
    rw [hH]
    change w + c * z ≤ s + c * (bestRationalParameter a b c : ℝ)
    change w + q * w ^ 2 ≤ s + q * s ^ 2 at hm
    nlinarith [hzw, hst]

end

end UnifiedPSD.TriangleSupportScalar
