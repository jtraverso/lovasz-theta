import BinaryFlowWarm
import BinaryScalingLevels
import BinaryScalingArithmetic

/-! # A binary capacity-scaling transition with a stored flow

The state stores the original matrix, the remaining precision ruler and the
current flow. Each transition reconstructs one capacity level from the original
input, doubles the stored flow and runs the complete binary warm-start loop.
-/

namespace UnifiedPSD.BinaryScalingStep

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryResidualTable (Word vertexCode)
open BinaryScalingLevels (level)

attribute [local irreducible] BinaryFlowWarm.run BinaryScalingArithmetic.divideMatrix
  BinaryScalingArithmetic.doubleMatrix BinaryScalingArithmetic.twoPower BinaryScalingArithmetic.zeroMatrix

variable {n : ℕ}

def input (c : Fin n → Fin n → ℕ) (a z : Fin n) : Word :=
  pairBits (vertexCode a, pairBits (vertexCode z, RationalMatrix.encode (fun i j => (c i j : ℚ))))

def source : Word → Word := extractPrefix
def sink : Word → Word := extractPrefix ∘ discardPrefix
def capacity : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def source_computes : PolyComputes source := extractPrefix_computes
noncomputable def sink_computes : PolyComputes sink := discardPrefix_computes.comp extractPrefix_computes
noncomputable def capacity_computes : PolyComputes capacity := discardPrefix_computes.comp discardPrefix_computes

@[simp] theorem source_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    source (input c a z) = vertexCode a := by simp [source, input]
@[simp] theorem sink_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    sink (input c a z) = vertexCode z := by simp [sink, input]
@[simp] theorem capacity_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    capacity (input c a z) = RationalMatrix.encode (fun i j => (c i j : ℚ)) := by simp [capacity, input]

def state (c : Fin n → Fin n → ℕ) (a z : Fin n) (r : Word) (b : UnitFlow.Matrix (Fin n)) : Word :=
  pairBits (input c a z, pairBits (r, RationalMatrix.encode (fun i j => (b i j : ℚ))))

def original : Word → Word := extractPrefix
def remaining : Word → Word := extractPrefix ∘ discardPrefix
def flow : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def original_computes : PolyComputes original := extractPrefix_computes
noncomputable def remaining_computes : PolyComputes remaining := discardPrefix_computes.comp extractPrefix_computes
noncomputable def flow_computes : PolyComputes flow := discardPrefix_computes.comp discardPrefix_computes

@[simp] theorem original_state (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (r : Word) (b : UnitFlow.Matrix (Fin n)) : original (state c a z r b) = input c a z := by
  simp [original, state]
@[simp] theorem remaining_state (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (r : Word) (b : UnitFlow.Matrix (Fin n)) : remaining (state c a z r b) = r := by
  simp [remaining, state]
@[simp] theorem flow_state (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (r : Word) (b : UnitFlow.Matrix (Fin n)) :
    flow (state c a z r b) = RationalMatrix.encode (fun i j => (b i j : ℚ)) := by
  simp [flow, state]

noncomputable def nextCapacity (x : Word) : Word := BinaryScalingArithmetic.divideMatrix
  (pairBits (BinaryScalingArithmetic.twoPower (remaining x).tail, capacity (original x)))
noncomputable def nextCapacity_computes : PolyComputes nextCapacity :=
  (((remaining_computes.comp tail_computes).comp BinaryScalingArithmetic.twoPower_computes).pair
    (original_computes.comp capacity_computes)).comp BinaryScalingArithmetic.divideMatrix_computes

theorem nextCapacity_state (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (r : Word) (b : UnitFlow.Matrix (Fin n)) :
    nextCapacity (state c a z r b) =
      RationalMatrix.encode (fun i j => (level c r.tail.length i j : ℚ)) := by
  unfold nextCapacity
  rw [remaining_state, original_state, capacity_input, BinaryScalingArithmetic.twoPower_eq,
    BinaryScalingArithmetic.divideMatrix_pack]
  rfl

noncomputable def warmInput (x : Word) : Word :=
  pairBits (source (original x), pairBits (sink (original x),
    pairBits (nextCapacity x, BinaryScalingArithmetic.doubleMatrix (flow x))))
noncomputable def warmInput_computes : PolyComputes warmInput :=
  (original_computes.comp source_computes).pair
    ((original_computes.comp sink_computes).pair
      (nextCapacity_computes.pair (flow_computes.comp BinaryScalingArithmetic.doubleMatrix_computes)))

theorem warmInput_state (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (r : Word) (b : UnitFlow.Matrix (Fin n)) :
    warmInput (state c a z r b) = BinaryFlowWarm.input (level c r.tail.length) a z
      (BinaryCapacityScaling.doubleFlow b) := by
  unfold warmInput
  rw [original_state, source_input, sink_input, nextCapacity_state, flow_state,
    BinaryScalingArithmetic.doubleMatrix_encode]
  simp only [BinaryFlowWarm.input, BinaryFlowAugment.input, BinaryCapacityScaling.doubleFlow,
    Int.cast_mul, Int.cast_ofNat]

noncomputable def advance (x : Word) : Word :=
  if remaining x = [] then x else
    pairBits (original x, pairBits ((remaining x).tail, BinaryFlowWarm.run (warmInput x)))
noncomputable def advance_computes : PolyComputes advance := by
  have hnext := original_computes.pair
    ((remaining_computes.comp tail_computes).pair (warmInput_computes.comp BinaryFlowWarm.run_computes))
  have h := (remaining_computes.comp isEmpty_computes).cond id_computes hnext
  unfold advance
  simpa only [Function.comp_def, decide_eq_true_eq, id_eq] using h

theorem advance_state (c : Fin n → Fin n → ℕ) (a z : Fin n) (r : Word) (hr : r ≠ []) (j : ℕ) :
    advance (state c a z r (BinaryCapacityScaling.flow j (level c r.length) a z)) =
      state c a z r.tail (BinaryCapacityScaling.flow (j + 1) (level c r.tail.length) a z) := by
  have hlen : r.length = r.tail.length + 1 := by
    cases r with
    | nil => exact False.elim (hr rfl)
    | cons b bs => simp
  have hfeas : UnitFlow.Feasible (level c r.tail.length) a z
      (BinaryCapacityScaling.doubleFlow (BinaryCapacityScaling.flow j (level c r.length) a z)) := by
    apply BinaryCapacityScaling.double_feasible
    rw [hlen, BinaryScalingLevels.level_succ]
    exact MaterializedFlowStorage.flow_feasible _ _ _ _
  unfold advance
  rw [remaining_state, ite_eq_right hr, original_state, warmInput_state, BinaryFlowWarm.run_input _ _ _ _ hfeas]
  rw [hlen, BinaryScalingLevels.refine_level]
  rfl

noncomputable def initial (x : Word) : Word :=
  pairBits (x, pairBits (x, BinaryScalingArithmetic.zeroMatrix (capacity x)))
noncomputable def initial_computes : PolyComputes initial :=
  id_computes.pair (id_computes.pair (capacity_computes.comp BinaryScalingArithmetic.zeroMatrix_computes))

theorem initial_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    initial (input c a z) = state c a z (input c a z)
      (BinaryCapacityScaling.flow 0 (level c (input c a z).length) a z) := by
  unfold initial
  rw [capacity_input, BinaryScalingArithmetic.zeroMatrix_encode]
  rfl

theorem iterate_input (c : Fin n → Fin n → ℕ) (a z : Fin n) (j : ℕ)
    (hj : j ≤ (input c a z).length) :
    advance^[j] (initial (input c a z)) = state c a z ((input c a z).drop j)
      (BinaryCapacityScaling.flow j (level c ((input c a z).drop j).length) a z) := by
  induction j with
  | zero => exact initial_input c a z
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hr : (input c a z).drop j ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      rw [advance_state c a z _ hr j]
      simp only [List.tail_drop]

end UnifiedPSD.BinaryScalingStep
