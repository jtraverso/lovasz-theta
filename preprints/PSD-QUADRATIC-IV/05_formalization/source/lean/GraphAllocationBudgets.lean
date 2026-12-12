import GraphSelectedBounds
import GraphBlockEdgePartition
import AllocationExecutionBounds
import BlockFastDP

/-! # Every generated message is bounded by the original global edge budget -/

open scoped BigOperators

namespace UnifiedPSD.GraphAllocationBudgets

open GraphSelectedValue GraphSelectedBounds GraphBlockGraphs GraphBlockEdgePartition
open FiniteBlockDecomposition BlockAllocationDP AllocationExecutionBounds

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_localBudgets (w : G.edgeSet → ℚ) :
    (∑ B ∈ blocks G Finset.univ,rationalLocalBudget G w B) = ∑ e,|w e| := by
  rw [← Finset.sum_coe_sort (blocks G Finset.univ) (rationalLocalBudget G w)]
  simpa only [rationalLocalBudget,blockEdgeToGlobal] using sum_block_edges G (fun e => |w e|)

/-- The trace records each generated block value and updated attachment
message. Their [0,W] bound follows from actual PSD coordinates and exact
block edge partition; no magnitude assumption is required. -/
theorem all_messages_in_input_budget (w : G.edgeSet → ℚ)
    (schedule : Schedule (blocks G Finset.univ))
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    ∀ q ∈ trace schedule localValue (fun _ => 0) (fun _ => 0),
      0 ≤ q ∧ q ≤ ∑ e,|w e| := by
  have hh := trace_bounds schedule localValue (rationalLocalBudget G w)
    (fun B _ => rationalLocalBudget_nonneg G w B)
    (fun B hB S hSB => rational_selected_bounds G w hSB (localValue B S) (hlocal B hB S hSB))
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => by simp)
  simpa only [potential,Finset.sum_const_zero,add_zero,sum_localBudgets] using hh

/-- The implementation makes exactly two local queries for each genuine
block, and the number of blocks is bounded by the number of graph edges. -/
theorem local_query_count (schedule : Schedule (blocks G Finset.univ)) :
    BlockFastDP.queryCount schedule ≤ 2 * Fintype.card G.edgeSet := by
  rw [BlockFastDP.queryCount_eq]
  exact Nat.mul_le_mul_left 2 (blocks_finset_card_le_edges G)

theorem generated_message_count (schedule : Schedule (blocks G Finset.univ))
    (localValue : Finset V → Finset V → ℚ) :
    (trace schedule localValue (fun _ => 0) (fun _ => 0)).length ≤
      4 * Fintype.card G.edgeSet + 1 := by
  rw [trace_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (blocks_finset_card_le_edges G)) 1

end

end UnifiedPSD.GraphAllocationBudgets
