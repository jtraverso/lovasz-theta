import BookFastMessages
import TriangleFreeFastMessages
import GraphAllocationDP
import BlockFastDP

/-!
# The concrete book/matching evaluation of the graph dynamic program

The local table contains the original-weight selected support values.
Book calls query only the listed small candidates; triangle-free calls
use the proved modified-weight matching reduction. This file proves
mathematical equality and reconstruction, independently of the binary
implementation and cost theorem for those local primitives.
-/

namespace UnifiedPSD.GraphFastAllocationDP

open ChordalBookStructure GraphBlockGraphs GraphSelectedValue GraphRationality
open GraphAllocationDP BlockAllocationDP BlockFastDP AllocationMessages
open BookFastMessages TriangleFreeFastMessages FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

inductive LocalModel (B : Finset V) : Type _
  | book (a b : V) (h : BookOn G B a b)
  | triangleFree (h : (blockGraph G B).CliqueFree 3)

def evaluate (w : G.edgeSet → ℚ) (localValue : Finset V → Finset V → ℚ)
    (model : (B : BlockIndex G) → LocalModel G B.val) : Evaluator V :=
  fun B p _ t F0 F1 => if hB : B ∈ blocks G Finset.univ then
    match model ⟨B,hB⟩ with
    | .book a b _ => fastBlockMessage a b B p t (localValue B) F0 F1
    | .triangleFree _ => matchingBlockMessage G w B p t F0 F1
  else 0

theorem evaluate_correct (w : G.edgeSet → ℚ)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (model : (B : BlockIndex G) → LocalModel G B.val)
    {B : Finset V} (hB : B ∈ blocks G Finset.univ) (p : V) (hp : p ∈ B)
    (t : Bool) (F0 F1 : V → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    evaluate G w localValue model B p hp t F0 F1 =
      blockMessage B p hp t (localValue B) F0 F1 := by
  simp only [evaluate,dite_eq_left hB]
  cases model ⟨B,hB⟩ with
  | book a b hb =>
    exact fastBlockMessage_eq G (fun e => (w e : ℝ)) hb hp t (localValue B) F0 F1
      (hlocal B hB) hfree
  | triangleFree ht =>
    exact matchingBlockMessage_eq G w ht p hp t (localValue B) F0 F1 (hlocal B hB) hfree

def runFast (w : G.edgeSet → ℚ) (schedule : Schedule (blocks G Finset.univ))
    (localValue : Finset V → Finset V → ℚ)
    (model : (B : BlockIndex G) → LocalModel G B.val) : ℚ :=
  runWith schedule (evaluate G w localValue model) (fun _ => 0) (fun _ => 0)

/-- The two concrete local procedures evaluate the original signed PSD
maximum. All graph reductions are discharged by actual book or
triangle-free hypotheses on each canonical block. -/
theorem phi_eq_runFast (w : G.edgeSet → ℚ) (schedule : Schedule (blocks G Finset.univ))
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (model : (B : BlockIndex G) → LocalModel G B.val) :
    phi G (fun e => (w e : ℝ)) = (runFast G w schedule localValue model : ℝ) := by
  rw [runFast,runWith_eq_run schedule localValue (evaluate G w localValue model)
    (fun B hB p hp t F0 F1 hf => evaluate_correct G w localValue hlocal model hB p hp t F0 F1 hf)
    _ _ (fun _ => le_rfl)]
  exact phi_eq_run G (fun e => (w e : ℝ)) schedule localValue hlocal

end

end UnifiedPSD.GraphFastAllocationDP
