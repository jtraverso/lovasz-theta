import BookStateOptimality
import TriangleFreeSelectedReduction

/-! # Exact candidate reduction when a selected book state omits a hub -/

namespace UnifiedPSD.BookStarPruning

open ChordalBookStructure GraphSelectedValue BookStateCandidates BookStateOptimality
open GraphBlockGraphs GraphPairCapacity MatchingStateReduction TriangleFreeSelectedReduction

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem endpoints_card_le_two {M : MatchingState G} (hM : M.val.card ≤ 1) :
    (endpoints G M).card ≤ 2 := by
  classical
  rcases M.val.eq_empty_or_nonempty with he | hn
  · simp [endpoints,he]
  · obtain ⟨e,he⟩ := hn
    have hm : M.val = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨he,fun f hf => (Finset.card_le_one.mp hM) f hf e he⟩
    simp only [endpoints,hm,Finset.singleton_biUnion]
    rw [GraphReciprocal.edge_toFinset]
    exact Finset.card_le_two

theorem selected_star_pruning (w : G.edgeSet → ℝ) (S : Finset V) (a : V)
    (hstar : ∀ u v,(blockGraph G S).Adj u v → u = a ∨ v = a) :
    ∃ K : Finset V,K ⊆ S ∧ K.card ≤ 2 ∧ selectedValue G w K = selectedValue G w S := by
  obtain ⟨M,hMS,hcard,hvalue⟩ := selected_star_optimizer G w S a hstar
  let K := endpoints G M
  have hKstar : ∀ u v,(blockGraph G K).Adj u v → u = a ∨ v = a := by
    intro u v ha
    exact hstar u v ⟨ha.1,hMS ha.2.1,hMS ha.2.2⟩
  refine ⟨K,hMS,endpoints_card_le_two G hcard,?_⟩
  apply le_antisymm (selectedValue_mono G w hMS)
  rw [hvalue,selectedValue_eq_matchingOptimum G w K
    (star_triangleFree (blockGraph G K) a hKstar)]
  exact matchingValue_le_optimum G w K M (Finset.Subset.refl _)

theorem candidate_of_missing_hub (w : G.edgeSet → ℝ)
    {a b p : V} {B S : Finset V} {t : Bool} (hbook : BookOn G B a b)
    (hSB : S ⊆ B) (hmissing : a ∉ S ∨ b ∉ S)
    (hparent : decide (p ∈ S) = t) :
    ∃ T ∈ candidates a b (B \ {a,b}) p t,
      T ⊆ S ∧ selectedValue G w T = selectedValue G w S := by
  have hex : ∃ c : V,∀ u v,(blockGraph G S).Adj u v → u = c ∨ v = c := by
    rcases hmissing with ha | hb
    · refine ⟨b,?_⟩
      intro u v hadj
      have hh := ((hbook.adj_iff u (hSB hadj.2.1) v (hSB hadj.2.2)).mp hadj.1).2
      rcases hh with hu | hu | hv | hv
      · exact (ha (hu ▸ hadj.2.1)).elim
      · exact Or.inl hu
      · exact (ha (hv ▸ hadj.2.2)).elim
      · exact Or.inr hv
    · refine ⟨a,?_⟩
      intro u v hadj
      have hh := ((hbook.adj_iff u (hSB hadj.2.1) v (hSB hadj.2.2)).mp hadj.1).2
      rcases hh with hu | hu | hv | hv
      · exact Or.inl hu
      · exact (hb (hu ▸ hadj.2.1)).elim
      · exact Or.inr hv
      · exact (hb (hv ▸ hadj.2.2)).elim
  obtain ⟨c,hc⟩ := hex
  obtain ⟨K,hKS,hcard,hvalue⟩ := selected_star_pruning G w S c hc
  let H := K ∩ {a,b}
  let L := K \ {a,b}
  have he : H ∪ L = K := by ext v; simp [H,L]; tauto
  have hH : H ⊆ {a,b} := Finset.inter_subset_right
  have hL : L ⊆ B \ {a,b} := by
    intro v hv
    obtain ⟨hvK,hvn⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hSB (hKS hvK),hvn⟩
  have hLc : L.card ≤ 2 := (Finset.card_le_card (Finset.sdiff_subset : L ⊆ K)).trans hcard
  exact candidate_of_sparse_release G w hH hL hLc (he ▸ hKS) hparent (he ▸ hvalue)

/-- Every selected subset of a book is dominated by a listed candidate
with the same support value and no additional charged child vertices. -/
theorem book_state_candidate_complete (w : G.edgeSet → ℝ)
    {a b p : V} {B S : Finset V} {t : Bool} (hbook : BookOn G B a b)
    (hSB : S ⊆ B) (hparent : decide (p ∈ S) = t) :
    ∃ T ∈ candidates a b (B \ {a,b}) p t,
      T ⊆ S ∧ selectedValue G w T = selectedValue G w S := by
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact candidate_of_both_hubs G w hbook hSB ha hb hparent
    · exact candidate_of_missing_hub G w hbook hSB (Or.inr hb) hparent
  · exact candidate_of_missing_hub G w hbook hSB (Or.inl ha) hparent

end

end UnifiedPSD.BookStarPruning
