import MaterializedOddMincut

/-! # Uniform signed-flow storage in the actual scaling loops

Every partial warm start is feasible, not only the final maximum flow.
Antisymmetry and the capacity inequalities bound both signs of every stored
flow entry by total input capacity. Halving and contraction do not enlarge
that common budget.
-/

namespace UnifiedPSD.MaterializedFlowStorage

open OAI.BinaryMatching UnitFlow
open MaterializedOddMincut (mass entry_le_mass)
open MaterializedScalingFlow (matrix)
open scoped BigOperators

variable {n : ℕ}

theorem feasible_entry_abs (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n))
    (hb : Feasible c a z b) (i j : Fin n) : (b i j).natAbs ≤ mass c := by
  have hij : b i j ≤ (mass c : ℤ) :=
    (hb.capacity i j).trans (by exact_mod_cast entry_le_mass c i j)
  have hji : b j i ≤ (mass c : ℤ) :=
    (hb.capacity j i).trans (by exact_mod_cast entry_le_mass c j i)
  have hlow : -(mass c : ℤ) ≤ b i j := by rw [hb.antisymm i j]; omega
  have habs : |b i j| ≤ (mass c : ℤ) := abs_le.mpr ⟨hlow, hij⟩
  have hcast : ((b i j).natAbs : ℤ) ≤ (mass c : ℤ) := by
    simpa only [Int.natCast_natAbs] using habs
  exact_mod_cast hcast

theorem flow_feasible (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    Feasible c a z (BinaryCapacityScaling.flow k c a z) := by
  induction k generalizing c with
  | zero => exact feasible_zero c a z
  | succ k ih =>
      exact BinaryCapacityScaling.warm_feasible c a z _
        (BinaryCapacityScaling.double_feasible c a z _ (ih (BinaryCapacityScaling.half c))) _

theorem warm_entry_abs (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n))
    (hb : Feasible c a z b) (k : ℕ) (i j : Fin n) :
    (BinaryCapacityScaling.warm c a z b k i j).natAbs ≤ mass c :=
  feasible_entry_abs c a z _ (BinaryCapacityScaling.warm_feasible c a z b hb k) i j

theorem flow_entry_abs (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n) (i j : Fin n) :
    (BinaryCapacityScaling.flow k c a z i j).natAbs ≤ mass c :=
  feasible_entry_abs c a z _ (flow_feasible k c a z) i j

/-- Every intermediate augmentation at every scaling refinement has the same budget. -/
theorem scaling_warm_entry_abs (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (t : ℕ) (i j : Fin n) :
    (BinaryCapacityScaling.warm c a z
      (BinaryCapacityScaling.doubleFlow (BinaryCapacityScaling.flow k (BinaryCapacityScaling.half c) a z))
      t i j).natAbs ≤ mass c :=
  warm_entry_abs c a z _
    (BinaryCapacityScaling.double_feasible c a z _ (flow_feasible k _ a z)) t i j

theorem half_mass_le (c : Fin n → Fin n → ℕ) : mass (BinaryCapacityScaling.half c) ≤ mass c := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact Nat.div_le_self _ _

theorem stored_flow_entry_abs (k : ℕ) (c : MaterializedScalingFlow.StoredMatrix ℕ n)
    (a z : Fin n) (i j : Fin n) :
    (matrix (MaterializedScalingFlow.flow k c a z).1 i j).natAbs ≤ mass (matrix c) := by
  rw [MaterializedScalingFlow.flow_matrix]
  exact flow_entry_abs k _ a z i j

end UnifiedPSD.MaterializedFlowStorage
