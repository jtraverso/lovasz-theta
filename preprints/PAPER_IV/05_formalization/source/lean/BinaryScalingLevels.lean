import MaterializedFlowStorage

/-! # Exact scaling levels and leading-zero invariance

Extra leading zero capacity bits do not change the deterministic flow chosen
by the existing scaling algorithm. This permits a binary implementation to
use the length of its encoded input as a computable iteration ruler.
-/

namespace UnifiedPSD.BinaryScalingLevels

open OAI.BinaryMatching
open MaterializedOddMincut (mass)

variable {n : ℕ}

def level (c : Fin n → Fin n → ℕ) (r : ℕ) : Fin n → Fin n → ℕ :=
  fun i j => c i j / 2 ^ r

@[simp] theorem level_zero (c : Fin n → Fin n → ℕ) : level c 0 = c := by
  funext i j
  simp [level]

theorem level_succ (c : Fin n → Fin n → ℕ) (r : ℕ) :
    level c (r + 1) = BinaryCapacityScaling.half (level c r) := by
  funext i j
  simp only [level, BinaryCapacityScaling.half, Nat.div_div_eq_div_mul, pow_succ]

theorem level_le (c : Fin n → Fin n → ℕ) (r : ℕ) (i j : Fin n) :
    level c r i j ≤ c i j := Nat.div_le_self _ _

theorem level_mass_le (c : Fin n → Fin n → ℕ) (r : ℕ) : mass (level c r) ≤ mass c := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact level_le c r i j

theorem flow_zero (k : ℕ) (a z : Fin n) :
    BinaryCapacityScaling.flow k (fun _ _ : Fin n => 0) a z = fun _ _ => 0 := by
  funext i j
  have h := MaterializedFlowStorage.flow_entry_abs k (fun _ _ : Fin n => 0) a z i j
  simp only [mass, Finset.sum_const_zero] at h
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem flow_leading_zero (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (hc : ∀ i j, c i j < 2 ^ k) (s : ℕ) :
    BinaryCapacityScaling.flow (k + s) c a z = BinaryCapacityScaling.flow k c a z := by
  induction k generalizing c with
  | zero =>
      have hz : c = fun _ _ => 0 := by
        funext i j
        have h := hc i j
        simp only [pow_zero] at h
        omega
      subst c
      rw [flow_zero, flow_zero]
  | succ k ih =>
      have hh : ∀ i j, BinaryCapacityScaling.half c i j < 2 ^ k := by
        intro i j
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        simpa only [pow_succ] using hc i j
      rw [Nat.succ_add]
      simp only [BinaryCapacityScaling.flow]
      rw [ih (BinaryCapacityScaling.half c) hh]

theorem flow_eq_maxFlow (L : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (hL : BinaryCapacityScaling.capacityBits c ≤ L) :
    BinaryCapacityScaling.flow L c a z = BinaryCapacityScaling.maxFlow c a z := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hL
  exact flow_leading_zero _ c a z (BinaryCapacityScaling.capacity_lt c) s

theorem refine_level (c : Fin n → Fin n → ℕ) (a z : Fin n) (j r : ℕ) :
    BinaryCapacityScaling.warm (level c r) a z
      (BinaryCapacityScaling.doubleFlow (BinaryCapacityScaling.flow j (level c (r + 1)) a z))
      (n * n) = BinaryCapacityScaling.flow (j + 1) (level c r) a z := by
  rw [level_succ]
  rfl

end UnifiedPSD.BinaryScalingLevels
