import RationalHeightBounds

/-! # Common-denominator closure and bit bounds for allocation messages

The denominator is the actual product of the reduced denominators of the
finite input table. Additive recurrences and maxima preserve this integer
scale. Bounds on their magnitudes are separate from denominator closure.
-/

open scoped BigOperators

namespace UnifiedPSD.CommonDenominatorBounds

open RationalHeightBounds

def commonDenominator (K : Finset ℚ) : ℕ := ∏ q ∈ K, q.den

def ScaledIntegral (D : ℕ) (q : ℚ) : Prop := ∃ n : ℤ, (D : ℚ) * q = n

theorem commonDenominator_pos (K : Finset ℚ) : 0 < commonDenominator K :=
  Finset.prod_pos (fun q _ => q.den_pos)

theorem den_dvd_commonDenominator (K : Finset ℚ) {q : ℚ} (hq : q ∈ K) :
    q.den ∣ commonDenominator K := Finset.dvd_prod_of_mem Rat.den hq

theorem scaledIntegral_of_den_dvd (D : ℕ) (q : ℚ) (hd : q.den ∣ D) : ScaledIntegral D q := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hqden : (q.den : ℚ) * q = q.num := by
    calc
      _ = (q.den : ℚ) * ((q.num : ℚ) / q.den) := congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
      _ = _ := by field_simp [q.den_ne_zero]
  rw [hk]
  push_cast
  calc
    _ = (k : ℚ) * ((q.den : ℚ) * q) := by ring
    _ = _ := by rw [hqden]

theorem den_dvd_of_scaledIntegral {D : ℕ} {q : ℚ} (hq : ScaledIntegral D q) : q.den ∣ D := by
  by_cases hD : D = 0
  · simp [hD]
  · obtain ⟨n, hn⟩ := hq
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have he : q = Rat.divInt n D := by
      rw [Rat.divInt_eq_div]
      apply (eq_div_iff hD').mpr
      simpa only [mul_comm] using hn
    rw [he]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd n D)

theorem scaledIntegral_iff_den_dvd (D : ℕ) (q : ℚ) :
    ScaledIntegral D q ↔ q.den ∣ D :=
  ⟨den_dvd_of_scaledIntegral, scaledIntegral_of_den_dvd D q⟩

theorem input_scaledIntegral (K : Finset ℚ) {q : ℚ} (hq : q ∈ K) :
    ScaledIntegral (commonDenominator K) q :=
  scaledIntegral_of_den_dvd _ _ (den_dvd_commonDenominator K hq)

theorem ScaledIntegral.zero (D : ℕ) : ScaledIntegral D 0 := ⟨0, by simp⟩

theorem ScaledIntegral.add {D : ℕ} {q r : ℚ}
    (hq : ScaledIntegral D q) (hr : ScaledIntegral D r) : ScaledIntegral D (q + r) := by
  obtain ⟨n, hn⟩ := hq
  obtain ⟨m, hm⟩ := hr
  refine ⟨n + m, ?_⟩
  push_cast
  rw [mul_add, hn, hm]

theorem ScaledIntegral.sub {D : ℕ} {q r : ℚ}
    (hq : ScaledIntegral D q) (hr : ScaledIntegral D r) : ScaledIntegral D (q - r) := by
  obtain ⟨n, hn⟩ := hq
  obtain ⟨m, hm⟩ := hr
  refine ⟨n - m, ?_⟩
  push_cast
  rw [mul_sub, hn, hm]

theorem ScaledIntegral.neg {D : ℕ} {q : ℚ}
    (hq : ScaledIntegral D q) : ScaledIntegral D (-q) := by
  obtain ⟨n, hn⟩ := hq
  refine ⟨-n, ?_⟩
  simp only [mul_neg, hn, Int.cast_neg]

theorem ScaledIntegral.max {D : ℕ} {q r : ℚ}
    (hq : ScaledIntegral D q) (hr : ScaledIntegral D r) : ScaledIntegral D (max q r) := by
  rcases le_total q r with h | h
  · simpa only [max_eq_right h] using hr
  · simpa only [max_eq_left h] using hq

theorem ScaledIntegral.min {D : ℕ} {q r : ℚ}
    (hq : ScaledIntegral D q) (hr : ScaledIntegral D r) : ScaledIntegral D (min q r) := by
  rcases le_total q r with h | h
  · simpa only [min_eq_left h] using hq
  · simpa only [min_eq_right h] using hr

theorem scaledIntegral_sum {I : Type*} (s : Finset I) (D : ℕ) (q : I → ℚ)
    (hq : ∀ i ∈ s, ScaledIntegral D (q i)) : ScaledIntegral D (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScaledIntegral.zero D
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hq i (by simp)).add (ih (fun j hj => hq j (by simp [hj])))

theorem commonDenominator_le_pow (K : Finset ℚ) (L : ℕ) (hK : ∀ q ∈ K, BitsBound q L) :
    commonDenominator K ≤ 2 ^ (K.card * L) := by
  calc
    _ ≤ ∏ _q ∈ K, 2 ^ L := Finset.prod_le_prod (fun q hq => (hK q hq).2)
    _ = _ := by simp [← Nat.pow_mul, Nat.mul_comm]

theorem commonDenominator_binary_length (K : Finset ℚ) (L : ℕ) (hK : ∀ q ∈ K, BitsBound q L) :
    (commonDenominator K).size ≤ K.card * L + 1 :=
  (Nat.size_le_size (commonDenominator_le_pow K L hK)).trans_eq Nat.size_pow

theorem scaled_integer_abs_bound {D W : ℕ} {q : ℚ} {n : ℤ}
    (hn : (D : ℚ) * q = n) (hq : |q| ≤ (W : ℚ)) : n.natAbs ≤ D * W := by
  have h : |(n : ℚ)| ≤ (D : ℚ) * W := by
    rw [← hn, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg D)
  have hcast : (n.natAbs : ℚ) = |(n : ℚ)| := by
    calc
      _ = ((n.natAbs : ℤ) : ℚ) := by simp
      _ = ((|n| : ℤ) : ℚ) := by rw [Int.natCast_natAbs]
      _ = _ := Int.cast_abs
  have hh : (n.natAbs : ℚ) ≤ ((D * W : ℕ) : ℚ) := by
    simpa only [hcast, Nat.cast_mul] using h
  exact_mod_cast hh

theorem scaled_integer_binary_length {D W K L : ℕ} {q : ℚ} {n : ℤ}
    (hn : (D : ℚ) * q = n) (hq : |q| ≤ (W : ℚ))
    (hD : D ≤ 2 ^ K) (hW : W ≤ 2 ^ L) : n.natAbs.size ≤ K + L + 1 := by
  have hh := (scaled_integer_abs_bound hn hq).trans (Nat.mul_le_mul hD hW)
  rw [← Nat.pow_add] at hh
  exact (Nat.size_le_size hh).trans_eq Nat.size_pow

theorem delta_abs_le (a b W : ℚ) (ha0 : 0 ≤ a) (haW : a ≤ W)
    (hb0 : 0 ≤ b) (hbW : b ≤ W) : |b - a| ≤ W := by
  apply abs_le.mpr
  constructor <;> linarith

theorem modified_weight_abs_le (w δu δv W : ℚ) (hw : |w| ≤ W)
    (hu : |δu| ≤ W) (hv : |δv| ≤ W) : |w + δu + δv| ≤ 3 * W := by
  calc
    _ ≤ |w + δu| + |δv| := abs_add_le (w + δu) δv
    _ ≤ |w| + |δu| + |δv| := add_le_add (abs_add_le w δu) le_rfl
    _ ≤ 3 * W := by linarith

end UnifiedPSD.CommonDenominatorBounds
