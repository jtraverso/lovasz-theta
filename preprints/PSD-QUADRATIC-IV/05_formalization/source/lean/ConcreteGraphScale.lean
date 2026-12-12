import ConcreteGraphOptimizer
import BookValueScale
import GraphBlockEdgeBudget

/-! # Uniform denominator for the actual graph optimizer

The one concrete finite table contains the input weights and the computed
small-candidate values for each computed book block. Every selected local
value and every dynamic-programming message has this common denominator.
-/

open scoped BigOperators
namespace UnifiedPSD.ConcreteGraphScale
open GraphClassAlgorithm GraphComputedFastDP ComputableLocalModel
open ComputableBlockEnumeration FiniteBlockDecomposition GraphBlockGraphs
open CommonDenominatorBounds RationalHeightBounds ConcreteGraphOptimizer
open GraphBlockEdgeBudget GraphBlockEdgePartition

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def localConstants (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) : Finset ℚ :=
  if hB : B ∈ computedBlocks G Finset.univ then
    match selectModel G B (permitted_of_input G hG hB) with
    | .book _ _ hb => BookValueScale.constants G w hb
    | .triangleFree _ => ∅
  else ∅

def constants (w : G.edgeSet → ℚ) (hG : classTest G = true) : Finset ℚ :=
  Finset.univ.image w ∪ (computedBlocks G Finset.univ).biUnion (localConstants G w hG)

theorem input_mem_constants (w : G.edgeSet → ℚ) (hG : classTest G = true) (e : G.edgeSet) :
    w e ∈ constants G w hG :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ e,rfl⟩)

theorem localConstants_subset (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) (hB : B ∈ computedBlocks G Finset.univ) :
    localConstants G w hG B ⊆ constants G w hG := by
  intro q hq
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B,hB,hq⟩)

theorem localValue_scaled (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) (hB : B ∈ computedBlocks G Finset.univ)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ScaledIntegral (commonDenominator (constants G w hG)) (localValue G w hG B S) := by
  simp only [localValue,evaluateLocal,dite_eq_left hB,dite_eq_left hSB]
  cases hm : selectModel G B (permitted_of_input G hG hB) with
  | book a b hb =>
    have hK : BookValueScale.constants G w hb ⊆ constants G w hG := by
      have hh := localConstants_subset G w hG B hB
      simpa only [localConstants,dite_eq_left hB,hm] using hh
    have hh := BookValueScale.value_scaled G w hb (constants G w hG) hK S hSB
    simpa only [BookValueScale.value,dite_eq_left hSB] using hh
  | triangleFree ht =>
    change ScaledIntegral _ (∑ e ∈ (TriangleFreeConcreteOutput.state G w S).val,w e)
    exact scaledIntegral_sum _ _ w (fun e _ => input_scaledIntegral _ (input_mem_constants G w hG e))

theorem localConstants_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) (B : Finset (Fin n)) :
    ∀ q ∈ localConstants G w hG B,BitsBound q (64*(L+1)) := by
  unfold localConstants
  split_ifs with hB
  · cases selectModel G B (permitted_of_input G hG hB) with
    | book a b hb => exact BookValueScale.constants_bits G w L hw hb
    | triangleFree ht => simp
  · simp

theorem constants_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    ∀ q ∈ constants G w hG,BitsBound q (64*(L+1)) := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hq
    exact (hw e).mono (by omega)
  · obtain ⟨B,_,hq⟩ := Finset.mem_biUnion.mp hq
    exact localConstants_bits G w hG L hw B q hq

private theorem eight_square_le {v e : ℕ} (h : v ≤ 2*e) : 8*v^2 ≤ 32*e^2 := by
  nlinarith [Nat.mul_le_mul h h]

theorem localConstants_card (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) :
    (localConstants G w hG B).card ≤ 32*(Fintype.card (blockGraph G B).edgeSet)^2 := by
  unfold localConstants
  split_ifs with hB
  · cases selectModel G B (permitted_of_input G hG hB) with
    | book a b hb =>
      exact (BookValueScale.constants_card_square G w hb).trans
        (eight_square_le (book_vertices_card_le_twice_edges G hb))
    | triangleFree ht => simp
  · simp

private theorem sum_square_budget {I : Type*} (A : Finset I) (e : I → ℕ) (m : ℕ)
    (he : ∑ i ∈ A,e i ≤ m) : ∑ i ∈ A,(e i)^2 ≤ m^2 := by
  have heach (i : I) (hi : i ∈ A) : e i ≤ m :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) hi).trans he
  calc
    _ ≤ ∑ i ∈ A,e i*m := Finset.sum_le_sum (fun i hi => by
      nlinarith [Nat.mul_le_mul_left (e i) (heach i hi)])
    _ = (∑ i ∈ A,e i)*m := (Finset.sum_mul ..).symm
    _ ≤ m^2 := by nlinarith [Nat.mul_le_mul_right m he]

theorem computed_edge_budget :
    (∑ B ∈ computedBlocks G Finset.univ,Fintype.card (blockGraph G B).edgeSet) =
      Fintype.card G.edgeSet := by
  rw [computedBlocks_eq,← Finset.sum_coe_sort]
  exact sum_card_block_edges G

theorem constants_card (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    (constants G w hG).card ≤ Fintype.card G.edgeSet + 32*(Fintype.card G.edgeSet)^2 := by
  have hs := sum_square_budget (computedBlocks G Finset.univ)
    (fun B => Fintype.card (blockGraph G B).edgeSet) (Fintype.card G.edgeSet)
    (computed_edge_budget G).le
  calc
    (constants G w hG).card ≤ (Finset.univ.image w).card +
        ((computedBlocks G Finset.univ).biUnion (localConstants G w hG)).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card G.edgeSet +
        ∑ B ∈ computedBlocks G Finset.univ,(localConstants G w hG B).card :=
      add_le_add (Finset.card_image_le.trans_eq (Finset.card_univ)) Finset.card_biUnion_le
    _ ≤ Fintype.card G.edgeSet +
        ∑ B ∈ computedBlocks G Finset.univ,32*(Fintype.card (blockGraph G B).edgeSet)^2 :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun B _ => localConstants_card G w hG B)) _
    _ = Fintype.card G.edgeSet +
        32*(∑ B ∈ computedBlocks G Finset.univ,(Fintype.card (blockGraph G B).edgeSet)^2) := by
      rw [Finset.mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 32 hs) _

theorem denominator_budget (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (constants G w hG)
    let m := Fintype.card G.edgeSet
    0 < D ∧ D ≤ 2^(64*(L+1)*(m+32*m^2)) ∧ D.size ≤ 64*(L+1)*(m+32*m^2)+1 :=
  UniformMessageScale.denominator_budget _ L _ (constants_card G w hG)
    (constants_bits G w hG L hw)

theorem trace_uniform_denominator (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (constants G w hG)
    let m := Fintype.card G.edgeSet
    ∀ q ∈ AllocationExecutionBounds.trace (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
      (localValue G w hG) (fun _ => 0) (fun _ => 0),
      q.den ∣ D ∧ q.den.size ≤ 64*(L+1)*(m+32*m^2)+1 :=
  UniformMessageScale.trace_uniform_denominator _ L _ (constants_card G w hG)
    (constants_bits G w hG L hw) _ _ (localValue_scaled G w hG)

/-- Candidate combinations for the selected book model; zero for the matching model. -/
def localCandidateBudget (hG : classTest G = true) (B : Finset (Fin n)) : ℕ :=
  if hB : B ∈ computedBlocks G Finset.univ then
    match selectModel G B (permitted_of_input G hG hB) with
    | .book a b _ => BookValueScale.candidateBudget (B \ {a,b}).card
    | .triangleFree _ => 0
  else 0

/-- Input weights plus all auxiliary small-book candidate combinations. -/
def candidateBudget (hG : classTest G = true) : ℕ :=
  Fintype.card G.edgeSet +
    ∑ B ∈ computedBlocks G Finset.univ,localCandidateBudget G hG B

theorem localConstants_card_sharp (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) :
    (localConstants G w hG B).card ≤ localCandidateBudget G hG B := by
  unfold localConstants localCandidateBudget
  split_ifs with hB
  · cases selectModel G B (permitted_of_input G hG hB) with
    | book a b hb => exact BookValueScale.constants_card_sharp G w hb
    | triangleFree ht => simp
  · simp

theorem localCandidateBudget_double_le (hG : classTest G = true)
    (B : Finset (Fin n)) :
    2 * localCandidateBudget G hG B ≤
      (Fintype.card (blockGraph G B).edgeSet)^2 +
        7 * Fintype.card (blockGraph G B).edgeSet := by
  unfold localCandidateBudget
  split_ifs with hB
  · cases selectModel G B (permitted_of_input G hG hB) with
    | book a b hb =>
      change 2 * BookValueScale.candidateBudget (B \ {a,b}).card ≤ _
      have he := book_edges_card G hb
      have hc := BookValueScale.candidateBudget_double (B \ {a,b}).card
      rw [← he] at hc
      have hp : 1 ≤ Fintype.card (blockGraph G B).edgeSet := by omega
      omega
    | triangleFree ht => simp
  · simp

theorem localCandidateBudget_le_four_square (hG : classTest G = true)
    (B : Finset (Fin n)) :
    localCandidateBudget G hG B ≤ 4 * (Fintype.card (blockGraph G B).edgeSet)^2 := by
  have hh := localCandidateBudget_double_le G hG B
  by_cases hz : Fintype.card (blockGraph G B).edgeSet = 0
  · simp only [hz,pow_two,Nat.mul_zero,Nat.zero_add] at hh ⊢
    omega
  · have hp : 1 ≤ Fintype.card (blockGraph G B).edgeSet := Nat.one_le_iff_ne_zero.mpr hz
    have hs : Fintype.card (blockGraph G B).edgeSet ≤
        (Fintype.card (blockGraph G B).edgeSet)^2 := by
      nlinarith [Nat.mul_le_mul_left (Fintype.card (blockGraph G B).edgeSet) hp]
    omega

theorem constants_card_candidateBudget (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    (constants G w hG).card ≤ candidateBudget G hG := by
  calc
    (constants G w hG).card ≤ (Finset.univ.image w).card +
        ((computedBlocks G Finset.univ).biUnion (localConstants G w hG)).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card G.edgeSet +
        ∑ B ∈ computedBlocks G Finset.univ,(localConstants G w hG B).card :=
      add_le_add (Finset.card_image_le.trans_eq Finset.card_univ) Finset.card_biUnion_le
    _ ≤ candidateBudget G hG := Nat.add_le_add_left
      (Finset.sum_le_sum (fun B _ => localConstants_card_sharp G w hG B)) _

theorem candidateBudget_double_le (hG : classTest G = true) :
    2 * candidateBudget G hG ≤
      (Fintype.card G.edgeSet)^2 + 9 * Fintype.card G.edgeSet := by
  have hsquare := sum_square_budget (computedBlocks G Finset.univ)
    (fun B => Fintype.card (blockGraph G B).edgeSet) (Fintype.card G.edgeSet)
    (computed_edge_budget G).le
  have hsum : 2 * (∑ B ∈ computedBlocks G Finset.univ,localCandidateBudget G hG B) ≤
      (∑ B ∈ computedBlocks G Finset.univ,(Fintype.card (blockGraph G B).edgeSet)^2) +
        7 * Fintype.card G.edgeSet := by
    calc
      _ = ∑ B ∈ computedBlocks G Finset.univ,2 * localCandidateBudget G hG B :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ B ∈ computedBlocks G Finset.univ,
          ((Fintype.card (blockGraph G B).edgeSet)^2 +
            7 * Fintype.card (blockGraph G B).edgeSet) :=
        Finset.sum_le_sum (fun B _ => localCandidateBudget_double_le G hG B)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,computed_edge_budget G]
  dsimp only [candidateBudget]
  omega

theorem candidateBudget_bounded_books (hG : classTest G = true) (k : ℕ)
    (hk : ∀ B ∈ computedBlocks G Finset.univ,∀ a b,
      ChordalBookStructure.BookOn G B a b → Fintype.card (blockGraph G B).edgeSet ≤ k) :
    candidateBudget G hG ≤ Fintype.card G.edgeSet + 4*k*Fintype.card G.edgeSet := by
  have hlocal (B : Finset (Fin n)) (hB : B ∈ computedBlocks G Finset.univ) :
      localCandidateBudget G hG B ≤ 4*k*Fintype.card (blockGraph G B).edgeSet := by
    have hh := localCandidateBudget_le_four_square G hG B
    unfold localCandidateBudget at hh ⊢
    rw [dite_eq_left hB] at hh ⊢
    cases hm : selectModel G B (permitted_of_input G hG hB) with
    | book a b hb =>
      simp only [hm] at hh
      dsimp only
      have he := hk B hB a b hb
      nlinarith [Nat.mul_le_mul_left (Fintype.card (blockGraph G B).edgeSet) he]
    | triangleFree ht => simp
  calc
    candidateBudget G hG ≤ Fintype.card G.edgeSet +
        ∑ B ∈ computedBlocks G Finset.univ,4*k*Fintype.card (blockGraph G B).edgeSet :=
      Nat.add_le_add_left (Finset.sum_le_sum hlocal) _
    _ = _ := by rw [← Finset.mul_sum,computed_edge_budget G]

theorem denominator_candidate_budget (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (constants G w hG)
    let T := candidateBudget G hG
    0 < D ∧ D ≤ 2^(64*(L+1)*T) ∧ D.size ≤ 64*(L+1)*T+1 := by
  have hp := commonDenominator_le_pow (constants G w hG) (64*(L+1))
    (constants_bits G w hG L hw)
  have he : (constants G w hG).card * (64*(L+1)) ≤
      64*(L+1)*candidateBudget G hG := by
    simpa only [Nat.mul_comm] using
      Nat.mul_le_mul_left (64*(L+1)) (constants_card_candidateBudget G w hG)
  have hd := hp.trans (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) he)
  exact ⟨commonDenominator_pos _,hd,(Nat.size_le_size hd).trans_eq Nat.size_pow⟩

theorem denominator_budget_sharp (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (constants G w hG)
    let m := Fintype.card G.edgeSet
    0 < D ∧ D ≤ 2^(32*(L+1)*(m^2+9*m)) ∧ D.size ≤ 32*(L+1)*(m^2+9*m)+1 := by
  have hd := denominator_candidate_budget G w hG L hw
  have he : 64*(L+1)*candidateBudget G hG ≤
      32*(L+1)*((Fintype.card G.edgeSet)^2+9*Fintype.card G.edgeSet) := by
    calc
      _ = 32*(L+1)*(2*candidateBudget G hG) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (candidateBudget_double_le G hG)
  have hb := hd.2.1.trans (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) he)
  exact ⟨hd.1,hb,(Nat.size_le_size hb).trans_eq Nat.size_pow⟩

theorem trace_uniform_denominator_sharp (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    let D := commonDenominator (constants G w hG)
    let m := Fintype.card G.edgeSet
    ∀ q ∈ AllocationExecutionBounds.trace (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
      (localValue G w hG) (fun _ => 0) (fun _ => 0),
      q.den ∣ D ∧ q.den.size ≤ 32*(L+1)*(m^2+9*m)+1 := by
  dsimp only
  have hd := denominator_budget_sharp G w hG L hw
  intro q hq
  have hdiv := (trace_uniform_denominator G w hG L hw q hq).1
  exact ⟨hdiv,(Nat.size_le_size (Nat.le_of_dvd hd.1 hdiv)).trans hd.2.2⟩

end UnifiedPSD.ConcreteGraphScale
