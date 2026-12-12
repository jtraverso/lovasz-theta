import ConcreteGraphScale
import ConstructiveAllocationTrace

/-! # Denominator bounds for the messages used by the concrete optimizer -/

open scoped BigOperators
namespace UnifiedPSD.ConcreteGraphExecutionScale
open GraphClassAlgorithm ConcreteGraphOptimizer ComputableBlockEnumeration
open CommonDenominatorBounds RationalHeightBounds

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def trace (w : G.edgeSet → ℚ) (hG : classTest G = true) : List ℚ :=
  ConstructiveAllocationTrace.trace (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
    (localValue G w hG) (ComputedGraphRecovery.select G w hG (localValue G w hG))
    (fun _ => 0) (fun _ => 0)

theorem trace_eq (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    trace G w hG =
      AllocationExecutionBounds.trace (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
        (localValue G w hG) (fun _ => 0) (fun _ => 0) := by
  apply ConstructiveAllocationTrace.trace_eq
  · rw [computedBlocks_eq]
    exact ComputedGraphRecovery.select_correct G w hG (localValue G w hG)
      (localValue_correct G w hG)
  · intro v
    exact le_rfl

theorem value_mem_trace (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    (optimize G w hG).value ∈ trace G w hG :=
  ConstructiveAllocationTrace.runRecover_value_mem_trace
    (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
    (localValue G w hG) (ComputedGraphRecovery.select G w hG (localValue G w hG))
    (fun _ => 0) (fun _ => 0)

theorem trace_uniform_denominator (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (ConcreteGraphScale.constants G w hG)
    let m := Fintype.card G.edgeSet
    ∀ q ∈ trace G w hG,q.den ∣ D ∧ q.den.size ≤ 64*(L+1)*(m+32*m^2)+1 := by
  rw [trace_eq]
  exact ConcreteGraphScale.trace_uniform_denominator G w hG L hw

theorem optimize_value_denominator (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (ConcreteGraphScale.constants G w hG)
    let m := Fintype.card G.edgeSet
    (optimize G w hG).value.den ∣ D ∧
      (optimize G w hG).value.den.size ≤ 64*(L+1)*(m+32*m^2)+1 :=
  trace_uniform_denominator G w hG L hw _ (value_mem_trace G w hG)

theorem trace_length_le (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    (trace G w hG).length ≤ 4*Fintype.card G.edgeSet+1 := by
  rw [trace_eq,AllocationExecutionBounds.trace_length,computedBlocks_eq]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (GraphBlockEdgePartition.blocks_finset_card_le_edges G)) 1

theorem trace_uniform_denominator_sharp (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (ConcreteGraphScale.constants G w hG)
    let m := Fintype.card G.edgeSet
    ∀ q ∈ trace G w hG,q.den ∣ D ∧ q.den.size ≤ 32*(L+1)*(m^2+9*m)+1 := by
  rw [trace_eq]
  exact ConcreteGraphScale.trace_uniform_denominator_sharp G w hG L hw

theorem optimize_value_denominator_sharp (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (ConcreteGraphScale.constants G w hG)
    let m := Fintype.card G.edgeSet
    (optimize G w hG).value.den ∣ D ∧
      (optimize G w hG).value.den.size ≤ 32*(L+1)*(m^2+9*m)+1 :=
  trace_uniform_denominator_sharp G w hG L hw _ (value_mem_trace G w hG)


end UnifiedPSD.ConcreteGraphExecutionScale
