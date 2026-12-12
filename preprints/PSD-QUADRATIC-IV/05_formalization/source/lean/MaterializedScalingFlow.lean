import MaterializedResidualSearch
import LeanPool.BeyondBethe.BeyondBethe.MachineRationalCompare
import LeanPool.BeyondBethe.BeyondBethe.RawRationalBitBounds

/-! # Capacity scaling with materialized states and counted residual tests

This module connects the existing augmenter-call budget with actual scans:
each augmenting-path search returns a materialized table and its measured
number of residual comparisons. Every comparison is implemented by the
verified polynomial-time signed-rational comparison machine below.

The composed search/flow is not yet asserted to belong to FP: its complete
binary serialization and bounded-loop machine realization remain separate.
-/

namespace UnifiedPSD.MaterializedScalingFlow

open OAI.BinaryMatching BeyondBethe Complexity
open scoped BigOperators

variable {n : ℕ}

abbrev StoredMatrix (R : Type*) (n : ℕ) := Vector (Vector R n) n

def matrix {R : Type*} (A : StoredMatrix R n) : Fin n → Fin n → R :=
  fun i j => A[i.val][j.val]

def freeze {R : Type*} (A : Fin n → Fin n → R) : StoredMatrix R n :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

@[simp] theorem matrix_freeze {R : Type*} (A : Fin n → Fin n → R) : matrix (freeze A) = A := by
  funext i j
  simp [matrix, freeze]

/-- On the input pair `(capacity, signed flow)`, return whether the arc is residual. -/
def residualFlag (word : List Bool) : List Bool :=
  machineIfHead (machineRawRatLeBit word) [false] [true]

theorem residualFlag_mem_FP : residualFlag ∈ Complexity.FP :=
  machineIfHead_mem_FP machineRawRatLeBit_mem_FP (machineConst_mem_FP [false])
    (machineConst_mem_FP [true])

theorem residualFlag_correct (c : ℕ) (b : ℤ) :
    residualFlag (pair (rawRatBinaryCode (rawRatOfRat (c : ℚ)))
      (rawRatBinaryCode (rawRatOfRat (b : ℚ)))) = [decide (b < (c : ℤ))] := by
  simp only [residualFlag, machineRawRatLeBit_encode, rawRatOfRat_value]
  by_cases h : b < (c : ℤ)
  · have hq : ¬ (c : ℚ) ≤ (b : ℚ) := by exact_mod_cast (not_le.mpr h)
    simp [hq, h]
  · have hq : (c : ℚ) ≤ (b : ℚ) := by exact_mod_cast (not_lt.mp h)
    simp [hq, h]

def augment (c : StoredMatrix ℕ n) (a z : Fin n) (b : StoredMatrix ℤ n) :
    StoredMatrix ℤ n × ℕ :=
  let paths := MaterializedResidualSearch.search (UnitMincut.residual (matrix c) (matrix b)) a n
  (match MaterializedResidualSearch.read paths.1 z with
    | none => b
    | some p => freeze (fun i j => matrix b i j + UnitFlow.pathFlow p i j), paths.2)

@[simp] theorem augment_matrix (c : StoredMatrix ℕ n) (a z : Fin n)
    (b : StoredMatrix ℤ n) :
    matrix (augment c a z b).1 = UnitMincut.augment (matrix c) a z (matrix b) := by
  simp only [augment, MaterializedResidualSearch.search_read, UnitMincut.augment]
  split <;> simp_all

theorem augment_calls (c : StoredMatrix ℕ n) (a z : Fin n) (b : StoredMatrix ℤ n) :
    (augment c a z b).2 ≤ n * (n * n) :=
  MaterializedResidualSearch.search_calls (UnitMincut.residual (matrix c) (matrix b)) a n

def warm (c : StoredMatrix ℕ n) (a z : Fin n) (b : StoredMatrix ℤ n) :
    ℕ → StoredMatrix ℤ n × ℕ
  | 0 => (b, 0)
  | k + 1 =>
      let prev := warm c a z b k
      let cur := augment c a z prev.1
      (cur.1, prev.2 + cur.2)

@[simp] theorem warm_matrix (c : StoredMatrix ℕ n) (a z : Fin n)
    (b : StoredMatrix ℤ n) (k : ℕ) :
    matrix (warm c a z b k).1 = BinaryCapacityScaling.warm (matrix c) a z (matrix b) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [warm, augment_matrix, ih, BinaryCapacityScaling.warm]

theorem warm_calls (c : StoredMatrix ℕ n) (a z : Fin n)
    (b : StoredMatrix ℤ n) (k : ℕ) : (warm c a z b k).2 ≤ k * (n * (n * n)) := by
  induction k with
  | zero => simp [warm]
  | succ k ih =>
      change (warm c a z b k).2 + (augment c a z (warm c a z b k).1).2 ≤ _
      calc
        _ ≤ k * (n * (n * n)) + n * (n * n) := Nat.add_le_add ih (augment_calls c a z _)
        _ = (k + 1) * (n * (n * n)) := by ring

def flow : ℕ → StoredMatrix ℕ n → Fin n → Fin n → StoredMatrix ℤ n × ℕ
  | 0, _, _, _ => (freeze (fun _ _ => 0), 0)
  | k + 1, c, a, z =>
      let prev := flow k (freeze (BinaryCapacityScaling.half (matrix c))) a z
      let cur := warm c a z (freeze (BinaryCapacityScaling.doubleFlow (matrix prev.1))) (n * n)
      (cur.1, prev.2 + cur.2)

@[simp] theorem flow_matrix (k : ℕ) (c : StoredMatrix ℕ n) (a z : Fin n) :
    matrix (flow k c a z).1 = BinaryCapacityScaling.flow k (matrix c) a z := by
  induction k generalizing c with
  | zero => simp [flow, BinaryCapacityScaling.flow]
  | succ k ih => simp only [flow, warm_matrix, matrix_freeze, ih, BinaryCapacityScaling.flow]

/-- Actual residual-predicate invocations across all materialized warm starts. -/
theorem flow_calls (k : ℕ) (c : StoredMatrix ℕ n) (a z : Fin n) :
    (flow k c a z).2 ≤ k * n ^ 5 := by
  induction k generalizing c with
  | zero => simp [flow]
  | succ k ih =>
      change (flow k (freeze (BinaryCapacityScaling.half (matrix c))) a z).2 +
        (warm c a z
          (freeze (BinaryCapacityScaling.doubleFlow
            (matrix (flow k (freeze (BinaryCapacityScaling.half (matrix c))) a z).1)))
          (n * n)).2 ≤ _
      calc
        _ ≤ k * n ^ 5 + (n * n) * (n * (n * n)) :=
          Nat.add_le_add (ih _) (warm_calls c a z _ (n * n))
        _ = (k + 1) * n ^ 5 := by ring

def maxFlow (c : StoredMatrix ℕ n) (a z : Fin n) : StoredMatrix ℤ n × ℕ :=
  flow (BinaryCapacityScaling.capacityBits (matrix c)) c a z

@[simp] theorem maxFlow_matrix (c : StoredMatrix ℕ n) (a z : Fin n) :
    matrix (maxFlow c a z).1 = BinaryCapacityScaling.maxFlow (matrix c) a z := by
  simp only [maxFlow, flow_matrix, BinaryCapacityScaling.maxFlow]

theorem maxFlow_calls (c : StoredMatrix ℕ n) (a z : Fin n) :
    (maxFlow c a z).2 ≤ BinaryCapacityScaling.capacityBits (matrix c) * n ^ 5 :=
  flow_calls _ c a z

def minCut (c : StoredMatrix ℕ n) (a z : Fin n) : Finset (Fin n) × ℕ :=
  let b := maxFlow c a z
  let paths := MaterializedResidualSearch.search (UnitMincut.residual (matrix c) (matrix b.1)) a n
  (ResidualSearch.reached (MaterializedResidualSearch.read paths.1), b.2 + paths.2)

@[simp] theorem minCut_fst (c : StoredMatrix ℕ n) (a z : Fin n) :
    (minCut c a z).1 = BinaryCapacityScaling.minCut (matrix c) a z := by
  simp only [minCut, MaterializedResidualSearch.search_read, maxFlow_matrix,
    BinaryCapacityScaling.minCut, BinaryCapacityScaling.terminalCut]

theorem minCut_calls (c : StoredMatrix ℕ n) (a z : Fin n) :
    (minCut c a z).2 ≤ BinaryCapacityScaling.capacityBits (matrix c) * n ^ 5 + n ^ 3 := by
  change (maxFlow c a z).2 +
    (MaterializedResidualSearch.search (UnitMincut.residual (matrix c)
      (matrix (maxFlow c a z).1)) a n).2 ≤ _
  convert Nat.add_le_add (maxFlow_calls c a z)
    (MaterializedResidualSearch.search_calls (UnitMincut.residual (matrix c)
      (matrix (maxFlow c a z).1)) a n) using 1
  ring

end UnifiedPSD.MaterializedScalingFlow
