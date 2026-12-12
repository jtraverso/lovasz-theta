import RationalMatchingSeparation
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Prod

/-! An explicit finite coordinate system for the matching separator.
The enumeration and its inverse use list operations, not Classical.choose.
The dimension is derived from that actual enumeration. -/

open scoped BigOperators

namespace UnifiedPSD.RationalMatchingCoordinates

open OAI.BinaryMatching RationalMatchingSeparation

def coordinateList (n : ℕ) : List (Pair n) := (edgeList n).dedup

def dimension (n : ℕ) : ℕ := (coordinateList n).length

def coordinateEquiv (n : ℕ) : Fin (dimension n) ≃ Pair n :=
  List.Nodup.getEquivOfForallMemList (coordinateList n)
    (List.nodup_dedup _) (fun e => List.mem_dedup.mpr (mem_edgeList e))

theorem dimension_eq_card (n : ℕ) : dimension n = Fintype.card (Pair n) := by
  simpa using Fintype.card_congr (coordinateEquiv n)

theorem dimension_eq_choose (n : ℕ) : dimension n = n.choose 2 := by
  rw [dimension_eq_card]
  simpa [Pair,Fintype.card_subtype] using
    (Fintype.card_product_filter_lt (α := Fin n))

theorem dimension_le_square (n : ℕ) : dimension n ≤ n * n := by
  rw [dimension_eq_card]
  exact (Fintype.card_subtype_le _).trans_eq (by simp)

theorem dimension_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ dimension n := by
  rw [dimension_eq_choose]
  have hh := Nat.choose_le_choose 2 hn
  norm_num at hh
  omega

def decode {n : ℕ} {R : Type*} (v : Fin (dimension n) → R) : Pair n → R :=
  fun e => v ((coordinateEquiv n).symm e)

def encode {n : ℕ} {R : Type*} (x : Pair n → R) : Fin (dimension n) → R :=
  fun i => x (coordinateEquiv n i)

@[simp] theorem decode_encode {n : ℕ} {R : Type*} (x : Pair n → R) :
    decode (encode x) = x := by ext e; simp [decode,encode]

@[simp] theorem encode_decode {n : ℕ} {R : Type*} (x : Fin (dimension n) → R) :
    encode (decode x) = x := by ext e; simp [decode,encode]

theorem sum_decode {n : ℕ} (a : Pair n → ℚ) (v : Fin (dimension n) → ℚ) :
    (∑ i, a (coordinateEquiv n i) * v i) = ∑ e, a e * decode v e := by
  simpa only [decode,Equiv.symm_apply_apply] using
    (coordinateEquiv n).sum_comp (fun e => a e * decode v e)

end UnifiedPSD.RationalMatchingCoordinates
