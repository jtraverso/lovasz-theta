import BookPaddedOptimizer
import BookCandidateEnumeration
import SelectedValueScale
import UniformMessageScale

/-! # One polynomial table scales every computed selected book value

Padded labels do not increase rational heights: every pushed weight is an
original edge weight or zero. The table consists of the computed values of
the small selected-state candidates, so its size depends on the actual
block, not the padded ambient labels. -/

open scoped BigOperators
namespace UnifiedPSD.BookValueScale
open RationalHeightBounds CommonDenominatorBounds PairRationalOracle
open RationalPairSelection GraphRationalityRestriction ChordalBookStructure
open GraphSelectedValue BookStarPruning BookStateCandidates
open BookCandidateEnumeration SelectedValueScale GraphBlockGraphs

theorem extendRational_bits {E F : Type*} [Fintype E] [DecidableEq F]
    (f : E ↪ F) (w : E → ℚ) (L : ℕ) (hw : ∀ e,BitsBound (w e) L) (j : F) :
    BitsBound (extendRational f w j) L := by
  classical
  by_cases hj : ∃ i,f i = j
  · obtain ⟨i,rfl⟩ := hj
    simpa [extendRational,f.injective.eq_iff] using hw i
  · have hz : extendRational f w j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (fun h => hj ⟨i,h⟩)
    rw [hz]
    exact bits_zero.mono (Nat.zero_le L)

theorem pad_bits {m : ℕ} (a : Fin m → ℚ) (L : ℕ)
    (ha : ∀ i,BitsBound (a i) L) (i : Fin (2+m)) :
    BitsBound (BookDirect.pad a i) L := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [BookDirect.pad] using bits_zero.mono (Nat.zero_le L)
  · intro j
    simpa [BookDirect.pad] using ha j

theorem output_value_bits {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (L : ℕ)
    (ha : ∀ i,BitsBound (a i) L) (hb : ∀ i,BitsBound (b i) L)
    (hc : BitsBound c L) :
    BitsBound (BookDirect.output a b c).value (64*(L+1)) := by
  obtain ⟨k,hk⟩ := selectPair_exists (BookDirect.pad a) (BookDirect.pad b) c (by omega)
  obtain ⟨i,j,_,rfl⟩ := (mem_indexedPairTable_iff _ _ _ k).mp
    (selectPair_mem _ _ _ k hk)
  have hh := pairOracle_bits _ _ _ _ _ L
    (pad_bits a L ha i) (pad_bits a L ha j)
    (pad_bits b L hb i) (pad_bits b L hb j) hc
    (pairOracle (BookDirect.pad a i) (BookDirect.pad a j)
      (BookDirect.pad b i) (BookDirect.pad b j) c).value (by simp)
  simpa [BookDirect.output,BookDirect.solveBook,BookDirect.selectBook,hk] using hh

private theorem small_table_card_bound (r s : ℕ) (hc : r+2 = s) :
    8*(1+r+r.choose 2) ≤ 8*s^2 := by
  have hchoose : r.choose 2 ≤ r^2 := by
    rw [Nat.choose_two_right]
    have hm := Nat.mul_le_mul_left r (Nat.sub_le r 1)
    rw [← pow_two] at hm
    exact (Nat.div_le_self _ 2).trans hm
  nlinarith

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem padded_value_bits (w : G.edgeSet → ℚ) (L : ℕ)
    (hw : ∀ e,BitsBound (w e) L) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    BitsBound (BookPaddedOptimizer.value G w hbook S hSB) (64*(L+1)) := by
  apply output_value_bits
  all_goals
    first | intro i | skip
    apply extendRational_bits
    intro e
    exact hw _

def value (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) : ℚ :=
  if hSB : S ⊆ B then BookPaddedOptimizer.value G w hbook S hSB else 0

theorem value_eq (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (value G w hbook S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  rw [value,dite_eq_left hSB]
  exact BookPaddedOptimizer.value_eq_selectedValue G w hbook S hSB

theorem value_bits (w : G.edgeSet → ℚ) (L : ℕ)
    (hw : ∀ e,BitsBound (w e) L) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) :
    BitsBound (value G w hbook S) (64*(L+1)) := by
  unfold value
  split_ifs with hSB
  · exact padded_value_bits G w L hw hbook S hSB
  · exact bits_zero.mono (Nat.zero_le _)

def constants (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) : Finset ℚ :=
  ((explicitCandidates a b (B \ {a,b}) a false) ∪
    (explicitCandidates a b (B \ {a,b}) a true)).image (value G w hbook)

theorem constants_eq (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) :
    constants G w hbook = bookConstants a b a B (value G w hbook) := by
  simp only [constants,bookConstants,explicitCandidates_eq]

theorem value_mem_constants (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    value G w hbook S ∈ constants G w hbook := by
  obtain ⟨T,hT,hTS,hval⟩ := book_state_candidate_complete G (fun e => (w e : ℝ)) hbook hSB
    (rfl : decide (a ∈ S) = decide (a ∈ S))
  have he : value G w hbook T = value G w hbook S := Rat.cast_injective (by
    rw [value_eq G w hbook T (hTS.trans hSB),value_eq G w hbook S hSB,hval])
  rw [constants_eq,bookConstants]
  apply Finset.mem_image.mpr
  refine ⟨T,?_,he⟩
  cases h : decide (a ∈ S)
  · exact Finset.mem_union_left _ (by simpa only [h] using hT)
  · exact Finset.mem_union_right _ (by simpa only [h] using hT)

theorem value_scaled (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (K : Finset ℚ) (hK : constants G w hbook ⊆ K)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ScaledIntegral (commonDenominator K) (value G w hbook S) :=
  input_scaledIntegral K (hK (value_mem_constants G w hbook S hSB))

theorem constants_bits (w : G.edgeSet → ℚ) (L : ℕ)
    (hw : ∀ e,BitsBound (w e) L) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) :
    ∀ q ∈ constants G w hbook,BitsBound q (64*(L+1)) := by
  intro q hq
  obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hq
  exact value_bits G w L hw hbook S

theorem constants_card (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) :
    (constants G w hbook).card ≤ 8 * (1 + (B \ {a,b}).card + (B \ {a,b}).card.choose 2) := by
  rw [constants_eq]
  exact bookConstants_card a b a B (value G w hbook)

theorem constants_card_square (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) :
    (constants G w hbook).card ≤ 8 * B.card^2 := by
  have hsub : ({a,b} : Finset (Fin n)) ⊆ B :=
    Finset.insert_subset_iff.mpr ⟨hbook.first_mem,Finset.singleton_subset_iff.mpr hbook.second_mem⟩
  have hc : (B \ {a,b}).card + 2 = B.card := by
    simpa only [Finset.card_pair hbook.hubs_ne] using Finset.card_sdiff_add_card_eq_card hsub
  exact (constants_card G w hbook).trans (small_table_card_bound _ _ hc)

/-! Choosing a hub as the auxiliary parent merges the two state tables.
This choice is used only to count values; the execution parent is unchanged. -/

theorem hub_candidate_union_card {V : Type*} [DecidableEq V]
    (a b : V) (L : Finset V) :
    ((explicitCandidates a b L a false) ∪
      (explicitCandidates a b L a true)).card ≤
        4 * (1 + L.card + L.card.choose 2) := by
  let H := ({a,b} : Finset V).powerset ×ˢ smallLeaves L
  have hsub (t : Bool) : explicitCandidates a b L a t ⊆
      H.image (fun q => q.1 ∪ q.2) := by
    intro S hS
    rw [explicitCandidates_eq] at hS
    obtain ⟨⟨A,T,hA,hT,hcard,rfl⟩,_⟩ := mem_candidates.mp hS
    refine Finset.mem_image.mpr ⟨(A ∪ parentSet a t,T),?_,?_⟩
    · apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powerset.mpr ?_,mem_smallLeaves.mpr ⟨hT,hcard⟩⟩
      exact Finset.union_subset hA (by cases t <;> simp [parentSet])
    · simp only [Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
  have hH : ({a,b} : Finset V).powerset.card ≤ 4 := by
    rw [Finset.card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) Finset.card_le_two).trans_eq (by norm_num)
  calc
    _ ≤ (H.image (fun q => q.1 ∪ q.2)).card :=
      Finset.card_le_card (Finset.union_subset (hsub false) (hsub true))
    _ ≤ H.card := Finset.card_image_le
    _ = ({a,b} : Finset V).powerset.card * (smallLeaves L).card :=
      Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul hH (smallLeaves_card L)

/-- The number of auxiliary hub/small-leaf combinations, before value deduplication. -/
def candidateBudget (leaves : ℕ) : ℕ := 4 * (1 + leaves + leaves.choose 2)

theorem candidateBudget_double (leaves : ℕ) :
    2 * candidateBudget leaves = (2 * leaves + 1)^2 + 7 := by
  induction leaves with
  | zero => norm_num [candidateBudget]
  | succ leaves ih =>
    simp only [candidateBudget] at ih ⊢
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem constants_card_sharp (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) :
    (constants G w hbook).card ≤ candidateBudget (B \ {a,b}).card := by
  exact Finset.card_image_le.trans (hub_candidate_union_card a b (B \ {a,b}))

end UnifiedPSD.BookValueScale
