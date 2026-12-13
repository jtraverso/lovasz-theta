import BookStarPruning
import BookCandidateEnumeration

/-!
# Polynomial selected-state evaluation for book messages

The fast maximum is over the explicit hub/small-leaf/parent candidates.
Equality with the full recurrence is proved from the actual PSD pruning
theorem and the nonpositive child charges.
-/

open scoped BigOperators

namespace UnifiedPSD.BookFastMessages

open AllocationMessages BookStateCandidates BookStarPruning BookCandidateEnumeration
open ChordalBookStructure GraphSelectedValue

variable {V : Type*} [DecidableEq V]

theorem candidates_nonempty (a b : V) (L : Finset V) (p : V) (t : Bool) :
    (candidates a b L p t).Nonempty := by
  refine ⟨parentSet p t,mem_candidates.mpr ⟨⟨∅,∅,by simp,by simp,by simp,by simp⟩,?_⟩⟩
  cases t <;> simp [parentSet]

theorem candidate_mem_blockStates {a b p : V} {B T : Finset V} {t : Bool}
    (ha : a ∈ B) (hb : b ∈ B) (hp : p ∈ B)
    (hT : T ∈ candidates a b (B \ {a,b}) p t) : T ∈ blockStates B p t := by
  obtain ⟨⟨H,L,hH,hL,_,rfl⟩,hparent⟩ := mem_candidates.mp hT
  refine mem_blockStates.mpr ⟨?_,hparent⟩
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
  · have hh : ({a,b} : Finset V) ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    exact hH.trans hh
  · exact hL.trans Finset.sdiff_subset
  · cases t <;> simp [parentSet,hp]

def fastBlockMessage (a b : V) (B : Finset V) (p : V) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) : ℚ :=
  (∑ v ∈ B.erase p,F0 v) +
    (explicitCandidates a b (B \ {a,b}) p t).sup'
      (by rw [explicitCandidates_eq]; exact candidates_nonempty a b _ p t)
      (chargedLocal B p localValue F0 F1)

section Graph

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual selected support value certifies the exact polynomial
candidate maximum in both parent states. -/
theorem fastBlockMessage_eq (w : G.edgeSet → ℝ)
    {a b p : V} {B : Finset V} (hbook : BookOn G B a b) (hp : p ∈ B)
    (t : Bool) (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G w S)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    fastBlockMessage a b B p t localValue F0 F1 =
      blockMessage B p hp t localValue F0 F1 := by
  unfold fastBlockMessage blockMessage
  simp only [explicitCandidates_eq]
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro T hT
    exact Finset.le_sup' (f := chargedLocal B p localValue F0 F1)
      (candidate_mem_blockStates hbook.first_mem hbook.second_mem hp hT)
  · apply Finset.sup'_le
    intro S hS
    obtain ⟨hSB,hparent⟩ := mem_blockStates.mp hS
    obtain ⟨T,hT,hTS,hvalue⟩ := book_state_candidate_complete G w hbook hSB hparent
    have hval : localValue S ≤ localValue T := by
      have he : (localValue S : ℝ) = (localValue T : ℝ) := by
        rw [hlocal S hSB,hlocal T (hTS.trans hSB),hvalue]
      exact le_of_eq (Rat.cast_injective he)
    exact (chargedLocal_mono_release B p localValue F0 F1 hfree hTS hval).trans
      (Finset.le_sup' (f := chargedLocal B p localValue F0 F1) hT)

/-- A maximizing candidate also supplies the local backtracking choice;
its selected graph has at most five vertices. -/
theorem fastBlockMessage_attained (w : G.edgeSet → ℝ)
    {a b p : V} {B : Finset V} (hbook : BookOn G B a b) (hp : p ∈ B)
    (t : Bool) (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G w S)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    ∃ T ∈ candidates a b (B \ {a,b}) p t,
      T.card ≤ 5 ∧ T ∈ blockStates B p t ∧
      blockMessage B p hp t localValue F0 F1 =
        localValue T + ∑ v ∈ B.erase p,if v ∈ T then F1 v else F0 v := by
  obtain ⟨T,hT,he⟩ := Finset.exists_mem_eq_sup'
    (candidates_nonempty a b (B \ {a,b}) p t) (chargedLocal B p localValue F0 F1)
  refine ⟨T,hT,candidate_vertices_le_five hT,
    candidate_mem_blockStates hbook.first_mem hbook.second_mem hp hT,?_⟩
  rw [← fastBlockMessage_eq G w hbook hp t localValue F0 F1 hlocal hfree,
    fastBlockMessage]
  simp only [explicitCandidates_eq]
  rw [he,child_state_sum]
  unfold chargedLocal
  ring

end Graph

end UnifiedPSD.BookFastMessages
