import BookRationalOracle

/-! # An actual book optimizer with at most two active leaves -/

namespace UnifiedPSD.BookSparseOptimizer

open GraphAllocation GraphRationality BookGraphCoordinates BookGraphReduction
open DiagonalCouplingSupport BookRationalOracle BookEdges

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sparse_book_optimizer (w : (@bookGraph ι).edgeSet → ℝ) :
    ∃ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
      SupportedCorrelation bookGraph R ∧
      objective bookGraph w R = phi bookGraph w ∧
      ∃ L : Finset ι, L.card ≤ 2 ∧
        ∀ i ∉ L, ∀ v : BookVertex ι, .inr i ≠ v → R (.inr i) v = 0 := by
  obtain ⟨u,v,hu,hv,hs,hR,hm⟩ := exists_two_coordinate_book_maximum
    (fun i => w (edgeLabel (some (.inl i))))
    (fun i => w (edgeLabel (some (.inr i)))) (w (edgeLabel none))
  let L := Finset.univ.filter (fun i => u (.inr i) ≠ 0 ∨ v (.inr i) ≠ 0)
  have hL : L.card ≤ 2 := by
    have he : L.card = (L.image (Sum.inr : ι → BookVertex ι)).card :=
      (Finset.card_image_of_injective _ Sum.inr_injective).symm
    rw [he]
    apply le_trans (Finset.card_le_card ?_) hs
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  refine ⟨coordinateMatrix u v,hR,?_,L,hL,?_⟩
  · apply (phi_eq_of_maximizer bookGraph w _ hR ?_).symm
    intro T hT
    rw [objective_eq_bookObjective w T hT,objective_eq_bookObjective w _ hR]
    exact hm T hT
  · intro i hi z hiz
    have hz : u (.inr i) = 0 ∧ v (.inr i) = 0 := by
      simpa [L] using hi
    cases z with
    | inl b =>
      rw [GraphReciprocal.supported_symmetric bookGraph _ hR]
      cases b
      · change coordinateMatrix u v firstHub (.inr i) = 0
        rw [coordinateMatrix_first_leaf]
        exact hz.1
      · change coordinateMatrix u v secondHub (.inr i) = 0
        rw [coordinateMatrix_second_leaf]
        exact hz.2
    | inr j =>
      exact hR.2.2 _ _ hiz (by simp [bookGraph])

end

end UnifiedPSD.BookSparseOptimizer
