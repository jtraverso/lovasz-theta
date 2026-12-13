import BookSparseOptimizer
import BookGraphIsomorphism
import GraphSelectedValue

/-! # Releasing inactive leaves of an actual selected book state -/

namespace UnifiedPSD.BookSelectedPruning

open GraphAllocation GraphRationality GraphRationalityInduced GraphRationalityEmbedding
open GraphRationalityAllocation GraphBlockGraphs GraphBlockInduced GraphEmbeddingTransport
open GraphSelectedValue ChordalBookStructure BookGraphIsomorphism BookGraphCoordinates
open BookSparseOptimizer

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem BookOn.restrict {B S : Finset V} {a b : V} (h : BookOn G B a b)
    (hSB : S ⊆ B) (ha : a ∈ S) (hb : b ∈ S) : BookOn G S a b :=
  ⟨ha,hb,h.hubs_ne,fun u hu v hv => h.adj_iff u (hSB hu) v (hSB hv)⟩

/-- An optimum on a selected book can be attained with at most two
active actual leaves. The zero rows are proved on an actual PSD matrix
transported back to the original vertex set. -/
theorem selected_book_pruning (w : G.edgeSet → ℝ) {S : Finset V} {a b : V}
    (h : BookOn G S a b) :
    ∃ L : Finset V, L ⊆ S \ {a,b} ∧ L.card ≤ 2 ∧
      selectedValue G w ({a,b} ∪ L) = selectedValue G w S := by
  classical
  let e := bookIso h
  let f := inducedBlockEmbedding G S
  let wS : (G.induce (S : Set V)).edgeSet → ℝ :=
    fun j => selectedWeight G w S (f.mapEdgeSet j)
  let wBook := fun j => wS (e.mapEdgeSet j)
  obtain ⟨R,hR,hval,L,hL,hzero⟩ := sparse_book_optimizer wBook
  let T := R.submatrix e.symm e.symm
  have hT : SupportedCorrelation (G.induce (S : Set V)) T :=
    supported_submatrix e.symm.toEmbedding R hR
  let Q := identityExtension S T
  have hQ : SupportedCorrelation (blockGraph G S) Q := identityExtension_supported G S T hT
  let L' : Finset V := L.image (fun i : Leaves S a b => i.val)
  have hL'S : L' ⊆ S \ {a,b} := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_sdiff.mpr ⟨i.property.1,by simp [i.property.2.1,i.property.2.2]⟩
  have hL' : L'.card ≤ 2 := Finset.card_image_le.trans hL
  have hAB : ({a,b} : Finset V) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨h.first_mem,Finset.singleton_subset_iff.mpr h.second_mem⟩
  have hKS : ({a,b} : Finset V) ∪ L' ⊆ S :=
    Finset.union_subset hAB (fun u hu => (Finset.mem_sdiff.mp (hL'S hu)).1)
  have hQT : Q.submatrix Subtype.val Subtype.val = T := identityExtension_restrict S T
  have hTR : T.submatrix e e = R := by ext u v; simp [T]
  have hobj1 := objective_pullback f (inducedBlockEmbedding_edges_surjective G S)
    (selectedWeight G w S) Q hQ
  change objective (G.induce (S : Set V)) wS (Q.submatrix Subtype.val Subtype.val) =
    objective (blockGraph G S) (selectedWeight G w S) Q at hobj1
  rw [hQT] at hobj1
  have hobj2 := objective_pullback e.toEmbedding e.mapEdgeSet.surjective wS T hT
  change objective bookGraph wBook (T.submatrix e e) = objective (G.induce (S : Set V)) wS T at hobj2
  rw [hTR] at hobj2
  have hQval : objective G w Q = selectedValue G w S := by
    rw [objective_restrict_of_supported G (blockGraph_le G S) Q hQ w]
    change objective (blockGraph G S) (selectedWeight G w S) Q = _
    rw [← hobj1,← hobj2,hval,phi_iso e wS]
    exact (phi_blockGraph_eq_induce G S (selectedWeight G w S)).symm
  refine ⟨L',hL'S,hL',selectedValue_eq_of_zero_rows G w hKS Q hQ hQval ?_⟩
  intro u hu v huv
  have hua : u ≠ a := fun he => hu (Finset.mem_union.mpr (Or.inl (by simp [he])))
  have hub : u ≠ b := fun he => hu (Finset.mem_union.mpr (Or.inl (by simp [he])))
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · let i : Leaves S a b := ⟨u,huS,hua,hub⟩
      have hei : e (.inr i) = (⟨u,huS⟩ : {u // u ∈ (S : Set V)}) := rfl
      have heiu : e.symm (⟨u,huS⟩ : {u // u ∈ (S : Set V)}) = .inr i := by
        rw [← hei,e.symm_apply_apply]
      have hiL : i ∉ L := by
        intro hi
        exact hu (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
      have hne : Sum.inr i ≠ e.symm (⟨v,hvS⟩ : {v // v ∈ (S : Set V)}) := by
        intro he
        have hh := congrArg e he
        rw [hei,e.apply_symm_apply] at hh
        exact huv (congrArg Subtype.val hh)
      change identityExtension S T u v = 0
      rw [identityExtension_entry,dite_eq_left huS,dite_eq_left hvS]
      change R (e.symm ⟨u,huS⟩) (e.symm ⟨v,hvS⟩) = 0
      rw [heiu]
      exact hzero i hiL _ hne
    · simp [Q,identityExtension_entry,huS,hvS]
  · simp [Q,identityExtension_entry,huS,huv]

end

end UnifiedPSD.BookSelectedPruning
