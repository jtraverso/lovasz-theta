import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! # Explicit numerator and denominator bounds for rational arithmetic

Bounds concern the reduced numerator and positive denominator. They follow
from the unreduced arithmetic formulas, so cancellation can only improve
the estimates. No complexity claim is supplied as a hypothesis.
-/

namespace UnifiedPSD.RationalHeightBounds

def Height (q : ℚ) (N : ℕ) : Prop := q.num.natAbs ≤ N ∧ q.den ≤ N

def BitsBound (q : ℚ) (L : ℕ) : Prop := Height q (2 ^ L)

theorem numerator_divInt_le (n d : ℤ) (hd : d ≠ 0) :
    (Rat.divInt n d).num.natAbs ≤ n.natAbs := by
  by_cases hn : n = 0
  · simp [hn]
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd))

theorem denominator_divInt_le (n d : ℤ) (hd : d ≠ 0) :
    (Rat.divInt n d).den ≤ d.natAbs := by
  have hh := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)
  rw [Int.natAbs_natCast] at hh
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hh

theorem Height.mono {q : ℚ} {N M : ℕ} (hq : Height q N) (hNM : N ≤ M) : Height q M :=
  ⟨hq.1.trans hNM, hq.2.trans hNM⟩

theorem Height.add {q r : ℚ} {N M : ℕ} (hq : Height q N) (hr : Height r M) :
    Height (q + r) (2 * N * M) := by
  have hd : (q.den : ℤ) * r.den ≠ 0 := mul_ne_zero (by exact_mod_cast q.den_ne_zero)
    (by exact_mod_cast r.den_ne_zero)
  constructor
  · rw [Rat.add_num_den]
    apply le_trans (numerator_divInt_le _ _ hd)
    apply le_trans (Int.natAbs_add_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have h₁ := Nat.mul_le_mul hq.1 hr.2
    have h₂ := Nat.mul_le_mul hq.2 hr.1
    nlinarith
  · have hden := Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos) (Rat.add_den_dvd q r)
    exact hden.trans ((Nat.mul_le_mul hq.2 hr.2).trans (by nlinarith))

theorem Height.neg {q : ℚ} {N : ℕ} (hq : Height q N) : Height (-q) N := by
  simpa [Height, Rat.neg_num, Rat.neg_den] using hq

theorem Height.sub {q r : ℚ} {N M : ℕ} (hq : Height q N) (hr : Height r M) :
    Height (q - r) (2 * N * M) := by simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem Height.mul {q r : ℚ} {N M : ℕ} (hq : Height q N) (hr : Height r M) :
    Height (q * r) (N * M) := by
  have hd : (q.den : ℤ) * r.den ≠ 0 := mul_ne_zero (by exact_mod_cast q.den_ne_zero)
    (by exact_mod_cast r.den_ne_zero)
  have he : q * r = Rat.divInt (q.num * r.num) ((q.den : ℤ) * r.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
  constructor
  · rw [he]
    apply le_trans (numerator_divInt_le _ _ hd)
    simpa only [Int.natAbs_mul] using Nat.mul_le_mul hq.1 hr.1
  · have hden := Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos) (Rat.mul_den_dvd q r)
    exact hden.trans (Nat.mul_le_mul hq.2 hr.2)

theorem Height.inv {q : ℚ} {N : ℕ} (hq : Height q N) : Height q⁻¹ N := by
  by_cases hn : q.num = 0
  · have hz : q = 0 := Rat.zero_of_num_zero hn
    simpa [hz] using hq
  · rw [Rat.inv_def]
    constructor
    · exact (numerator_divInt_le _ _ hn).trans (by simpa using hq.2)
    · exact (denominator_divInt_le _ _ hn).trans hq.1

theorem Height.div {q r : ℚ} {N M : ℕ} (hq : Height q N) (hr : Height r M) :
    Height (q / r) (N * M) := by simpa only [div_eq_mul_inv] using hq.mul hr.inv

theorem Height.abs {q : ℚ} {N : ℕ} (hq : Height q N) : Height |q| N := by
  rcases le_total 0 q with h | h
  · simpa only [abs_of_nonneg h] using hq
  · simpa only [abs_of_nonpos h] using hq.neg

theorem Height.min {q r : ℚ} {N : ℕ} (hq : Height q N) (hr : Height r N) :
    Height (min q r) N := by
  rcases le_total q r with h | h
  · simpa only [min_eq_left h] using hq
  · simpa only [min_eq_right h] using hr

theorem Height.max {q r : ℚ} {N : ℕ} (hq : Height q N) (hr : Height r N) :
    Height (max q r) N := by
  rcases le_total q r with h | h
  · simpa only [max_eq_right h] using hr
  · simpa only [max_eq_left h] using hq

theorem BitsBound.mono {q : ℚ} {L M : ℕ} (hq : BitsBound q L) (hLM : L ≤ M) :
    BitsBound q M := Height.mono hq (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hLM)

theorem BitsBound.add {q r : ℚ} {L M : ℕ} (hq : BitsBound q L) (hr : BitsBound r M) :
    BitsBound (q + r) (L + M + 1) := by
  simpa only [BitsBound, Nat.pow_add, Nat.pow_one, mul_assoc, mul_comm, mul_left_comm] using Height.add hq hr

theorem BitsBound.neg {q : ℚ} {L : ℕ} (hq : BitsBound q L) : BitsBound (-q) L := Height.neg hq

theorem BitsBound.sub {q r : ℚ} {L M : ℕ} (hq : BitsBound q L) (hr : BitsBound r M) :
    BitsBound (q - r) (L + M + 1) := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem BitsBound.mul {q r : ℚ} {L M : ℕ} (hq : BitsBound q L) (hr : BitsBound r M) :
    BitsBound (q * r) (L + M) := by
  simpa only [BitsBound, Nat.pow_add] using Height.mul hq hr

theorem BitsBound.inv {q : ℚ} {L : ℕ} (hq : BitsBound q L) : BitsBound q⁻¹ L := Height.inv hq

theorem BitsBound.div {q r : ℚ} {L M : ℕ} (hq : BitsBound q L) (hr : BitsBound r M) :
    BitsBound (q / r) (L + M) := by
  simpa only [BitsBound, Nat.pow_add] using Height.div hq hr

theorem BitsBound.sq {q : ℚ} {L : ℕ} (hq : BitsBound q L) : BitsBound (q ^ 2) (2 * L) := by
  simpa only [pow_two, two_mul] using hq.mul hq

theorem BitsBound.abs {q : ℚ} {L : ℕ} (hq : BitsBound q L) : BitsBound |q| L := Height.abs hq

theorem BitsBound.min {q r : ℚ} {L : ℕ} (hq : BitsBound q L) (hr : BitsBound r L) :
    BitsBound (min q r) L := Height.min hq hr

theorem BitsBound.max {q r : ℚ} {L : ℕ} (hq : BitsBound q L) (hr : BitsBound r L) :
    BitsBound (max q r) L := Height.max hq hr

theorem bits_zero : BitsBound 0 0 := by norm_num [BitsBound, Height]
theorem bits_one : BitsBound 1 0 := by norm_num [BitsBound, Height]
theorem bits_two : BitsBound 2 1 := by norm_num [BitsBound, Height]

/-- A height exponent L bounds both ordinary binary lengths by L+1. -/
theorem binary_length_le {q : ℚ} {L : ℕ} (hq : BitsBound q L) :
    q.num.natAbs.size ≤ L + 1 ∧ q.den.size ≤ L + 1 := by
  constructor
  · exact (Nat.size_le_size hq.1).trans_eq Nat.size_pow
  · exact (Nat.size_le_size hq.2).trans_eq Nat.size_pow

end UnifiedPSD.RationalHeightBounds
