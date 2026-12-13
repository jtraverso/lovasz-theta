import GraphMatchingMatrices
import BinaryConcreteMatching
import ConstructiveAllocationDP

/-! # Graph correctness of the matching returned by the binary machine

The decoded state is the matching selected by the closed binary solver.
Only its optimum and incidence are used; no equality of tie choices with
the earlier reference recovery is assumed.
-/

namespace UnifiedPSD.BinaryTriangleOracle
open scoped BigOperators
open OAI.BinaryMatching
open GraphMatchingMatrices SortedGraphMatching GraphPairCapacity
open MatchingStateReduction TriangleFreeFastMessages GraphAllocation GraphRationality GraphReciprocal
open GraphBlockGraphs GraphSelectedValue ConstructiveAllocationDP GraphTriangleFreeOracle

attribute [local irreducible] BinaryRationalMatching.selected BinaryRationalMatching.optimum

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)

def state (d : Fin n → ℚ) (S : Finset (Fin n)) : MatchingState G :=
  let h := BinaryRationalMatching.selected_correct (inputEdges G S) (sortedWeight G w d)
  decodeState G S (BinaryRationalMatching.selected (inputEdges G S) (sortedWeight G w d)) h.1 h.2.1

attribute [local irreducible] state

theorem state_endpoints (d : Fin n → ℚ) (S : Finset (Fin n)) :
    endpoints G (state G w d S) ⊆ S := by
  unfold state
  exact decoded_endpoints G _ _ _ _

theorem state_score (d : Fin n → ℚ) (S : Finset (Fin n)) :
    matchingValue G (modifiedWeight G w d) (state G w d S) =
      matchingOptimum G (modifiedWeight G w d) S := by
  unfold state
  rw [decoded_score,(BinaryRationalMatching.selected_correct
    (inputEdges G S) (sortedWeight G w d)).2.2.1,BinaryRationalMatching.optimum_eq]
  exact concreteValue_eq G w d S

omit [DecidableRel G.Adj] in
theorem modifiedWeight_zero : modifiedWeight G w (fun _ => 0) = w := by
  funext e
  simp only [modifiedWeight,add_zero]

def localValue (_B S : Finset (Fin n)) : ℚ := concreteValue G w (fun _ => 0) S
def localSquares (_B S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  incidenceLift (BinaryOptionalEncoding.maskMatrix
    (BinaryRationalMatching.selected (inputEdges G S) (sortedWeight G w (fun _ => 0))))
noncomputable def selector : Selector (Fin n) := fun B p _ t F0 F1 =>
  selectedFromMatching G p t (state G w (parentCharge F0 F1 p) (stateDomain B p t))

theorem localValue_eq (B S : Finset (Fin n)) :
    localValue G w B S = matchingOptimum G w S := by
  rw [localValue,concreteValue_eq,modifiedWeight_zero]

theorem localValue_correct {B : Finset (Fin n)} (hB : (blockGraph G B).CliqueFree 3)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (localValue G w B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  rw [localValue_eq]
  exact (TriangleFreeFastMessages.selectedValue_cast_matching G w hB hSB).symm

theorem localOutput_correct (B S : Finset (Fin n)) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation (blockGraph G S) R ∧
      (∀ u v,R u v^2 = (localSquares G w B S u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (localValue G w B S : ℝ) := by
  obtain ⟨R,hR,hQ,he⟩ := TriangleFreeConcreteOutput.matching_realized G
    (state G w (fun _ => 0) S) S (state_endpoints G w (fun _ => 0) S)
  have hs : localSquares G w B S =
      TriangleFreeConcreteOutput.squaredMatrixOf G (state G w (fun _ => 0) S) := by
    unfold localSquares state
    exact incidenceLift_decoded G _ _ _ _
  refine ⟨R,hR,?_,?_⟩
  · intro u v
    rw [hs]
    exact hQ u v
  · change PSDEdmonds.weightValue G (fun e => (w e : ℝ)) (squaredVector G R) = _
    rw [← he,TriangleFreeSelectedReduction.incidence_weightValue]
    have hm := state_score G w (fun _ => 0) S
    rw [modifiedWeight_zero] at hm
    rw [localValue_eq]
    change (∑ e ∈ (state G w (fun _ => 0) S).val,(w e : ℝ)) = _
    change (∑ e ∈ (state G w (fun _ => 0) S).val,w e) = _ at hm
    exact_mod_cast hm

theorem selector_correct {B : Finset (Fin n)} (hB : (blockGraph G B).CliqueFree 3)
    (p : Fin n) (hp : p ∈ B) (t : Bool) (F0 F1 : Fin n → ℚ)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    selector G w B p hp t F0 F1 ∈ AllocationMessages.blockStates B p t ∧
      localScore B p (localValue G w B) F0 F1 (selector G w B p hp t F0 F1) =
        AllocationMessages.blockMessage B p hp t (localValue G w B) F0 F1 := by
  refine ⟨selectedFromMatching_mem G B p hp t _ (state_endpoints G w _ _),?_⟩
  exact (TriangleMatchingStateSelection.selectedFromMatching_correct G w hB p hp t
    (localValue G w B) F0 F1 (fun S hS => localValue_correct G w hB S hS) hfree
    (state G w (parentCharge F0 F1 p) (stateDomain B p t))
    (state_endpoints G w _ _) (state_score G w _ _)).symm

end UnifiedPSD.BinaryTriangleOracle
