import MaterializedOddMincut
import RationalOddSeparation

/-! # Polynomial comparison budget for the rational odd-cut separator

Clearing at most `n^2` reduced denominators gives an explicit polynomial
capacity-bit budget. The stored implementation returns exactly the previously
verified rational minimum odd cut. The bound measures residual comparisons;
complete binary-machine serialization remains a separate obligation.
-/

namespace UnifiedPSD.MaterializedRationalSeparator

open RationalHeightBounds CommonDenominatorBounds
open MaterializedScalingFlow (freeze matrix)
open MaterializedOddMincut (mass)
open scoped BigOperators

variable {n : ℕ}

theorem entries_card (c : Fin n → Fin n → ℚ) :
    (RationalOddSeparation.entries c).card ≤ n * n := by
  calc
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
    _ = n * n := by simp

theorem denominator_le (c : Fin n → Fin n → ℚ) (L : ℕ)
    (hc : ∀ i j, BitsBound (c i j) L) :
    RationalOddSeparation.denominator c ≤ 2 ^ (n * n * L) := by
  apply (commonDenominator_le_pow (RationalOddSeparation.entries c) L ?_).trans
  · exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (Nat.mul_le_mul_right L (entries_card c))
  · intro q hq
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact hc i j

theorem capacity_le (c : Fin n → Fin n → ℚ) (L : ℕ)
    (hc : ∀ i j, BitsBound (c i j) L) (i j : Fin n) :
    RationalOddSeparation.capacity c i j ≤ 2 ^ (n * n * L + L) := by
  have hD : BitsBound (RationalOddSeparation.denominator c : ℚ) (n * n * L) := by
    constructor
    · simpa using denominator_le c L hc
    · simpa using (Nat.one_le_two_pow (n := n * n * L))
  have hprod := (hD.mul (hc i j)).1
  change (((RationalOddSeparation.denominator c : ℚ) * c i j).num.toNat) ≤ _
  have hnat := Int.toNat_add_toNat_neg_eq_natAbs
    (((RationalOddSeparation.denominator c : ℚ) * c i j).num)
  omega

theorem capacity_mass_le (c : Fin n → Fin n → ℚ) (L : ℕ)
    (hc : ∀ i j, BitsBound (c i j) L) :
    mass (RationalOddSeparation.capacity c) ≤ n * n * 2 ^ (n * n * L + L) := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 ^ (n * n * L + L) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun j _ => capacity_le c L hc i j)
    _ = _ := by simp; ring

/-- A polynomial height for every capacity in every contracted subproblem. -/
theorem capacity_mass_bits (c : Fin n → Fin n → ℚ) (L : ℕ)
    (hc : ∀ i j, BitsBound (c i j) L) :
    (mass (RationalOddSeparation.capacity c)).size ≤ n * n + n * n * L + L + 1 := by
  have hm := (capacity_mass_le c L hc).trans
    (Nat.mul_le_mul_right (2 ^ (n * n * L + L)) (Nat.le_of_lt (Nat.lt_two_pow_self (n := n * n))))
  rw [← Nat.pow_add] at hm
  have hb := (Nat.size_le_size hm).trans_eq Nat.size_pow
  omega

def minimumOddCut (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) : Finset (Fin n) × ℕ :=
  MaterializedOddMincut.oddCut (freeze (RationalOddSeparation.capacity c)) U

@[simp] theorem minimumOddCut_fst (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) :
    (minimumOddCut c U).1 = RationalOddSeparation.minimumOddCut c U := by
  simp only [minimumOddCut, MaterializedOddMincut.oddCut_fst,
    MaterializedScalingFlow.matrix_freeze, RationalOddSeparation.minimumOddCut]

/-- Actual residual tests in the rational separator, polynomial in `n` and `L`. -/
theorem minimumOddCut_calls (c : Fin n → Fin n → ℚ) (L : ℕ)
    (hc : ∀ i j, BitsBound (c i j) L) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) :
    (minimumOddCut c U).2 ≤
      (U.card - 1) * n * n * ((n * n + n * n * L + L + 1) * n ^ 5 + n ^ 3) := by
  have h := MaterializedOddMincut.oddCut_calls (freeze (RationalOddSeparation.capacity c)) U he hU
  simp only [MaterializedScalingFlow.matrix_freeze] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (capacity_mass_bits c L hc)) _))

end UnifiedPSD.MaterializedRationalSeparator
