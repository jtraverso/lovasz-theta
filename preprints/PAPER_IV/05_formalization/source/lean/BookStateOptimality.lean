import BookSelectedPruning
import BookStateCandidates

/-! # Candidate selected states retain the exact PSD support value -/

namespace UnifiedPSD.BookStateOptimality

open GraphSelectedValue BookStateCandidates ChordalBookStructure BookSelectedPruning

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem candidate_of_sparse_release (w : G.edgeSet → ℝ)
    {a b p : V} {B S H L : Finset V} {t : Bool}
    (hH : H ⊆ {a,b}) (hL : L ⊆ B \ {a,b}) (hcard : L.card ≤ 2)
    (hK : H ∪ L ⊆ S) (hparent : decide (p ∈ S) = t)
    (hvalue : selectedValue G w (H ∪ L) = selectedValue G w S) :
    ∃ T ∈ candidates a b (B \ {a,b}) p t,
      T ⊆ S ∧ selectedValue G w T = selectedValue G w S := by
  let T := H ∪ L ∪ parentSet p t
  have hP : parentSet p t ⊆ S := by
    cases t
    · simp [parentSet]
    · have hp : p ∈ S := by simpa using hparent
      simpa [parentSet] using hp
  have hTS : T ⊆ S := Finset.union_subset hK hP
  have hpt : decide (p ∈ T) = t := by
    cases t
    · have hp : p ∉ S := by simpa using hparent
      have hn : p ∉ T := fun h => hp (hTS h)
      simp [hn]
    · have hp : p ∈ T := by simp [T,parentSet]
      simp [hp]
  refine ⟨T,mem_candidates.mpr ⟨⟨H,L,hH,hL,hcard,rfl⟩,hpt⟩,hTS,?_⟩
  apply le_antisymm (selectedValue_mono G w hTS)
  rw [← hvalue]
  exact selectedValue_mono G w Finset.subset_union_left

theorem candidate_of_both_hubs (w : G.edgeSet → ℝ)
    {a b p : V} {B S : Finset V} {t : Bool} (hbook : BookOn G B a b)
    (hSB : S ⊆ B) (ha : a ∈ S) (hb : b ∈ S)
    (hparent : decide (p ∈ S) = t) :
    ∃ T ∈ candidates a b (B \ {a,b}) p t,
      T ⊆ S ∧ selectedValue G w T = selectedValue G w S := by
  obtain ⟨L,hLS,hcard,hvalue⟩ := selected_book_pruning G w
    (BookOn.restrict G hbook hSB ha hb)
  have hLB : L ⊆ B \ {a,b} := by
    intro v hv
    obtain ⟨hvS,hvn⟩ := Finset.mem_sdiff.mp (hLS hv)
    exact Finset.mem_sdiff.mpr ⟨hSB hvS,hvn⟩
  have hK : ({a,b} : Finset V) ∪ L ⊆ S :=
    Finset.union_subset (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
      (fun v hv => (Finset.mem_sdiff.mp (hLS hv)).1)
  exact candidate_of_sparse_release G w (Finset.Subset.refl _) hLB hcard hK hparent hvalue

end

end UnifiedPSD.BookStateOptimality
