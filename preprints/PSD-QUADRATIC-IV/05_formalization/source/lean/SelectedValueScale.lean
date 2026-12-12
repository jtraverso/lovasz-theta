import BookFastMessages
import RationalMatchingValues

/-!
# A polynomial precomputed table controls every selected-value denominator

Arbitrary selected book subsets have the value of one listed small
candidate. Triangle-free selected values are sums of original matching
edge weights. Thus the denominator scale does not need an exponential
table of selected subsets.
-/

open scoped BigOperators

namespace UnifiedPSD.SelectedValueScale

open BookFastMessages BookStarPruning BookStateCandidates ChordalBookStructure
open GraphSelectedValue GraphBlockGraphs GraphPairCapacity
open MatchingStateReduction TriangleFreeSelectedReduction CommonDenominatorBounds
open RationalMatchingValues

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem selected_triangleFree_scaled (D : ℕ) (w : G.edgeSet → ℚ)
    (hinput : ∀ e,ScaledIntegral D (w e))
    {S : Finset V} (hS : (blockGraph G S).CliqueFree 3) (q : ℚ)
    (hq : (q : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    ScaledIntegral D q := by
  obtain ⟨M,_,hval⟩ := selectedValue_attained_by_matching G (fun e => (w e : ℝ)) S hS
  have he : q = matchingValue G w M := Rat.cast_injective
    (hq.trans (hval.trans (cast_matchingValue G w M).symm))
  rw [he,matchingValue]
  exact scaledIntegral_sum M.val D w (fun e _ => hinput e)

theorem selected_book_scaled (D : ℕ) (w : G.edgeSet → ℝ)
    {B : Finset V} {a b p : V} (hbook : BookOn G B a b)
    (localValue : Finset V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G w S)
    (htable : ∀ t,∀ T ∈ candidates a b (B \ {a,b}) p t,ScaledIntegral D (localValue T)) :
    ∀ S ⊆ B,ScaledIntegral D (localValue S) := by
  intro S hSB
  obtain ⟨T,hT,hTS,hval⟩ := book_state_candidate_complete G w hbook hSB
    (rfl : decide (p ∈ S) = decide (p ∈ S))
  have he : localValue S = localValue T := Rat.cast_injective (by
    rw [hlocal S hSB,hlocal T (hTS.trans hSB),hval])
  rw [he]
  exact htable _ T hT

def bookConstants (a b p : V) (B : Finset V) (localValue : Finset V → ℚ) : Finset ℚ :=
  ((candidates a b (B \ {a,b}) p false) ∪
    (candidates a b (B \ {a,b}) p true)).image localValue

omit [Fintype V] [DecidableRel G.Adj] in
theorem bookConstants_card (a b p : V) (B : Finset V) (localValue : Finset V → ℚ) :
    (bookConstants a b p B localValue).card ≤
      8 * (1 + (B \ {a,b}).card + (B \ {a,b}).card.choose 2) := by
  apply (Finset.card_image_le).trans
  apply (Finset.card_union_le _ _).trans
  have h0 := candidates_card a b (B \ {a,b}) p false
  have h1 := candidates_card a b (B \ {a,b}) p true
  omega

theorem selected_book_commonDenominator (w : G.edgeSet → ℝ)
    {B : Finset V} {a b p : V} (hbook : BookOn G B a b)
    (localValue : Finset V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G w S) :
    ∀ S ⊆ B,ScaledIntegral (commonDenominator (bookConstants a b p B localValue))
      (localValue S) := by
  apply selected_book_scaled G _ w hbook localValue hlocal
  intro t T hT
  apply input_scaledIntegral
  apply Finset.mem_image.mpr
  refine ⟨T,?_,rfl⟩
  cases t
  · exact Finset.mem_union_left _ hT
  · exact Finset.mem_union_right _ hT

end

end UnifiedPSD.SelectedValueScale
