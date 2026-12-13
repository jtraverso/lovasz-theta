import BinaryOddMincut
import CommonDenominatorBounds

/-! Exact rational odd-cut separation using the executable capacity-scaling
algorithm. Clearing denominators is explicit and performs no rounding.
This is correctness of the separator, not yet its encoded binary cost. -/

open scoped BigOperators

namespace UnifiedPSD.RationalOddSeparation

open CommonDenominatorBounds
open OAI.BinaryMatching.UnitFlow OAI.BinaryMatching.OddCutParity

variable {n : ℕ}

def entries (c : Fin n → Fin n → ℚ) : Finset ℚ :=
  Finset.univ.image (fun p : Fin n × Fin n => c p.1 p.2)

def denominator (c : Fin n → Fin n → ℚ) : ℕ := commonDenominator (entries c)

def capacity (c : Fin n → Fin n → ℚ) (i j : Fin n) : ℕ :=
  ((denominator c : ℚ) * c i j).num.toNat

theorem denominator_pos (c : Fin n → Fin n → ℚ) : 0 < denominator c :=
  commonDenominator_pos _

theorem capacity_eq (c : Fin n → Fin n → ℚ) (hc : ∀ i j, 0 ≤ c i j)
    (i j : Fin n) : (capacity c i j : ℚ) = (denominator c : ℚ) * c i j := by
  have hmem : c i j ∈ entries c :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  obtain ⟨z,hz⟩ := input_scaledIntegral (entries c) hmem
  change (denominator c : ℚ) * c i j = (z : ℚ) at hz
  have hz0 : 0 ≤ z := by
    have hh : (0 : ℚ) ≤ (z : ℚ) := hz ▸ mul_nonneg (Nat.cast_nonneg _) (hc i j)
    exact_mod_cast hh
  change (((denominator c : ℚ) * c i j).num.toNat : ℚ) = _
  rw [hz,Rat.num_intCast]
  exact_mod_cast Int.toNat_of_nonneg hz0

theorem capacity_symmetric (c : Fin n → Fin n → ℚ)
    (hc : ∀ i j, c i j = c j i) : ∀ i j, capacity c i j = capacity c j i := by
  intro i j
  simp only [capacity,hc i j]

def cutValue (c : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, c i j

theorem scaled_cutValue (c : Fin n → Fin n → ℚ) (hc : ∀ i j, 0 ≤ c i j)
    (S : Finset (Fin n)) :
    (cutCapacity (capacity c) S : ℚ) = (denominator c : ℚ) * cutValue c S := by
  simp only [cutCapacity,cutValue,Nat.cast_sum,capacity_eq c hc,Finset.mul_sum]

def minimumOddCut (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) : Finset (Fin n) :=
  BinaryOddMincut.oddCut (capacity c) U

theorem minimumOddCut_correct (c : Fin n → Fin n → ℚ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (U : Finset (Fin n)) (heven : Even U.card) (hU : 2 ≤ U.card) :
    OddSide U (minimumOddCut c U) ∧
      ∀ S, OddSide U S → cutValue c (minimumOddCut c U) ≤ cutValue c S := by
  obtain ⟨hodd,hmin⟩ := BinaryOddMincut.oddCut_correct (capacity c)
    (capacity_symmetric c hsym) U heven hU
  refine ⟨hodd,fun S hS => ?_⟩
  have hh : (cutCapacity (capacity c) (minimumOddCut c U) : ℚ) ≤
      (cutCapacity (capacity c) S : ℚ) := by exact_mod_cast hmin S hS
  rw [scaled_cutValue c hc,scaled_cutValue c hc] at hh
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (denominator_pos c))).mp hh

/-- Return an actual violated odd cut, or certify all odd-cut lower bounds. -/
def separate (c : Fin n → Fin n → ℚ) (U : Finset (Fin n))
    (threshold : ℚ) : Option (Finset (Fin n)) :=
  let S := minimumOddCut c U
  if cutValue c S < threshold then some S else none

theorem separate_none_iff (c : Fin n → Fin n → ℚ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (U : Finset (Fin n)) (heven : Even U.card) (hU : 2 ≤ U.card)
    (threshold : ℚ) :
    separate c U threshold = none ↔ ∀ S, OddSide U S → threshold ≤ cutValue c S := by
  obtain ⟨hodd,hmin⟩ := minimumOddCut_correct c hc hsym U heven hU
  constructor
  · intro hh S hS
    have hn : threshold ≤ cutValue c (minimumOddCut c U) := by
      by_contra hn
      have ht := lt_of_not_ge hn
      simp [separate,ht] at hh
    exact hn.trans (hmin S hS)
  · intro hh
    have hn := not_lt_of_ge (hh _ hodd)
    simp [separate,hn]

theorem separate_some_spec (c : Fin n → Fin n → ℚ)
    (hc : ∀ i j, 0 ≤ c i j) (hsym : ∀ i j, c i j = c j i)
    (U : Finset (Fin n)) (heven : Even U.card) (hU : 2 ≤ U.card)
    (threshold : ℚ) (S : Finset (Fin n)) (hS : separate c U threshold = some S) :
    OddSide U S ∧ cutValue c S < threshold := by
  dsimp only [separate] at hS
  split_ifs at hS with ht
  · cases hS
    exact ⟨(minimumOddCut_correct c hc hsym U heven hU).1,ht⟩

end UnifiedPSD.RationalOddSeparation
