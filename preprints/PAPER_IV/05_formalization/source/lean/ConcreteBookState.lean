import BookFastMessages
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.MinMax

/-! # Executable selected-state recovery for a book message

The list generator enumerates zero, one, and two leaves directly. The same
rational objective chooses the returned state and evaluates its message.
-/

open scoped BigOperators
namespace UnifiedPSD.ConcreteBookState

open BookCandidateEnumeration BookStateCandidates BookFastMessages AllocationMessages
open ChordalBookStructure GraphSelectedValue

variable {V : Type*} [LinearOrder V]

def leafChoices (L : Finset V) : List (Finset V) :=
  [∅] ++ L.sort.map (fun v => {v}) ++
    L.sort.flatMap (fun u => L.sort.map (fun v => {u,v}))

theorem mem_leafChoices (L T : Finset V) :
    T ∈ leafChoices L ↔ T ∈ explicitSmallLeaves L := by
  simp [leafChoices,explicitSmallLeaves,Finset.mem_image,Prod.exists,
    and_assoc,exists_and_left]

def candidateList (a b : V) (L : Finset V) (p : V) (t : Bool) : List (Finset V) :=
  ([∅,{a},{b},{a,b}].flatMap (fun H =>
    (leafChoices L).map (fun T => H ∪ T ∪ parentSet p t))).filter
      (fun T => decide (decide (p ∈ T) = t))

theorem mem_candidateList (a b : V) (L : Finset V) (p : V) (t : Bool) (T : Finset V) :
    T ∈ candidateList a b L p t ↔ T ∈ explicitCandidates a b L p t := by
  simp [candidateList,explicitCandidates,explicitHubs,mem_leafChoices,
    Finset.mem_image,Prod.exists,and_assoc,exists_and_left]
  simp only [or_and_right]

def selectState (a b : V) (B : Finset V) (p : V) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) : Finset V :=
  ((candidateList a b (B \ {a,b}) p t).argmax
    (chargedLocal B p localValue F0 F1)).getD (parentSet p t)

theorem selectState_spec (a b : V) (B : Finset V) (p : V) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) :
    selectState a b B p t localValue F0 F1 ∈ explicitCandidates a b (B \ {a,b}) p t ∧
      ∀ T ∈ explicitCandidates a b (B \ {a,b}) p t,
        chargedLocal B p localValue F0 F1 T ≤
          chargedLocal B p localValue F0 F1 (selectState a b B p t localValue F0 F1) := by
  have hne : candidateList a b (B \ {a,b}) p t ≠ [] := by
    obtain ⟨T,hT⟩ := candidates_nonempty a b (B \ {a,b}) p t
    have hm := (mem_candidateList a b (B \ {a,b}) p t T).mpr
      (by rwa [explicitCandidates_eq])
    intro he
    simp only [he,List.not_mem_nil] at hm
  cases hsel : (candidateList a b (B \ {a,b}) p t).argmax
      (chargedLocal B p localValue F0 F1) with
  | none => exact False.elim (hne (List.argmax_eq_none.mp hsel))
  | some S =>
    have hS : S ∈ explicitCandidates a b (B \ {a,b}) p t :=
      (mem_candidateList a b (B \ {a,b}) p t S).mp (List.argmax_mem hsel)
    have he : selectState a b B p t localValue F0 F1 = S := by
      simp only [selectState,hsel,Option.getD_some]
    rw [he]
    refine ⟨hS,?_⟩
    intro T hT
    exact List.le_of_mem_argmax (f := chargedLocal B p localValue F0 F1)
      ((mem_candidateList a b (B \ {a,b}) p t T).mpr hT) hsel

/-- The executable selected state realizes the very same fast message. -/
theorem fastMessage_eq_selected (a b : V) (B : Finset V) (p : V) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) :
    fastBlockMessage a b B p t localValue F0 F1 =
      localValue (selectState a b B p t localValue F0 F1) +
        ∑ v ∈ B.erase p,
          if v ∈ selectState a b B p t localValue F0 F1 then F1 v else F0 v := by
  obtain ⟨hS,hmax⟩ := selectState_spec a b B p t localValue F0 F1
  have he : (explicitCandidates a b (B \ {a,b}) p t).sup'
      (by rw [explicitCandidates_eq]; exact candidates_nonempty a b _ p t)
      (chargedLocal B p localValue F0 F1) =
      chargedLocal B p localValue F0 F1 (selectState a b B p t localValue F0 F1) :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' _ hS)
  rw [fastBlockMessage,he,child_state_sum]
  unfold chargedLocal
  ring

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Contract for constructive global allocation: admissibility, at most
five selected vertices, and attainment of the full block recurrence. -/
theorem selectState_correct (w : G.edgeSet → ℝ)
    {a b p : V} {B : Finset V} (hbook : BookOn G B a b) (hp : p ∈ B)
    (t : Bool) (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G w S)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    selectState a b B p t localValue F0 F1 ∈ blockStates B p t ∧
      (selectState a b B p t localValue F0 F1).card ≤ 5 ∧
      blockMessage B p hp t localValue F0 F1 =
        localValue (selectState a b B p t localValue F0 F1) +
          ∑ v ∈ B.erase p,
            if v ∈ selectState a b B p t localValue F0 F1 then F1 v else F0 v := by
  have hS := (selectState_spec a b B p t localValue F0 F1).1
  rw [explicitCandidates_eq] at hS
  refine ⟨candidate_mem_blockStates hbook.first_mem hbook.second_mem hp hS,
    candidate_vertices_le_five hS,?_⟩
  rw [← fastBlockMessage_eq G w hbook hp t localValue F0 F1 hlocal hfree]
  exact fastMessage_eq_selected a b B p t localValue F0 F1

end UnifiedPSD.ConcreteBookState
