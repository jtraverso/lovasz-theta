import RationalOptionalMatching
import TriangleFreeFastMessages
import TriangleMatchingStateSelection
import GraphComputedFastDP

/-! Executable sorted-pair transport for the actual graph matching
interface, with checked correctness and constructive state recovery.
Unordered-pair representative choice occurs only in proofs of correctness,
never in the numerical program. -/

open scoped BigOperators
namespace UnifiedPSD.SortedGraphMatching
open OAI.BinaryMatching
open GraphReciprocal MatchingStateReduction
variable {n : ℕ}

def pairSym (e : Pair n) : Sym2 (Fin n) := s(e.val.1, e.val.2)

theorem pairSym_injective : Function.Injective (@pairSym n) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Subtype.ext (Prod.ext ha hb)
  · have h' : f.val.2 < f.val.1 := by simpa only [ha,hb] using e.property
    exact (lt_asymm f.property h').elim

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def edgeAt (e : Pair n) (h : G.Adj e.val.1 e.val.2) : G.edgeSet :=
  ⟨pairSym e, G.mem_edgeSet.mpr h⟩

def inputEdges (S : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun e => G.Adj e.val.1 e.val.2 ∧ e.val.1 ∈ S ∧ e.val.2 ∈ S)

def sortedWeight (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (e : Pair n) : ℚ :=
  if h : G.Adj e.val.1 e.val.2 then w (edgeAt G e h) + d e.val.1 + d e.val.2 else 0

/-- Used only in proofs, to compare with the existing ambient graph model. -/
noncomputable def encode (e : G.edgeSet) : Pair n :=
  if h : edgeLeft G e < edgeRight G e then
    ⟨(edgeLeft G e, edgeRight G e),h⟩
  else
    ⟨(edgeRight G e, edgeLeft G e),
      lt_of_le_of_ne (le_of_not_gt h) (edge_endpoints_distinct G e).symm⟩

omit [DecidableRel G.Adj] in
theorem pairSym_encode (e : G.edgeSet) : pairSym (encode G e) = e.val := by
  unfold encode
  split_ifs
  · exact edge_rep G e
  · calc
      _ = s(edgeLeft G e,edgeRight G e) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
      _ = e.val := edge_rep G e

omit [DecidableRel G.Adj] in
theorem encode_injective : Function.Injective (encode G) := by
  intro e f h
  apply Subtype.ext
  simpa only [pairSym_encode] using congrArg pairSym h

noncomputable def encodeEmbedding : G.edgeSet ↪ Pair n :=
  ⟨encode G,encode_injective G⟩

omit [DecidableRel G.Adj] in
theorem encode_endpoints (e : G.edgeSet) :
    {(encode G e).val.1,(encode G e).val.2} = e.val.toFinset := by
  rw [← pairSym_encode G e]
  exact Sym2.toFinset_mk_eq.symm

omit [DecidableRel G.Adj] in
theorem encode_adj (e : G.edgeSet) : G.Adj (encode G e).val.1 (encode G e).val.2 := by
  apply G.mem_edgeSet.mp
  rw [show s((encode G e).val.1,(encode G e).val.2) = e.val from pairSym_encode G e]
  exact e.property

omit [DecidableRel G.Adj] in
theorem edgeAt_encode (e : G.edgeSet) :
    edgeAt G (encode G e) (encode_adj G e) = e :=
  Subtype.ext (pairSym_encode G e)

theorem mem_inputEdges_encode (S : Finset (Fin n)) (e : G.edgeSet) :
    encode G e ∈ inputEdges G S ↔ e.val.toFinset ⊆ S := by
  rw [← encode_endpoints G e]
  simp [inputEdges,encode_adj G e,Finset.insert_subset_iff]

theorem sortedWeight_encode (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (e : G.edgeSet) :
    sortedWeight G w d (encode G e) = modifiedWeight G w d e := by
  simp only [sortedWeight,dite_eq_left (encode_adj G e),edgeAt_encode]
  unfold modifiedWeight encode
  split_ifs <;> ring

noncomputable def encodeMatching (M : GraphPairCapacity.MatchingState G) : Finset (Pair n) :=
  M.val.map (encodeEmbedding G)

theorem encoded_subset (S : Finset (Fin n)) (M : GraphPairCapacity.MatchingState G)
    (hM : endpoints G M ⊆ S) : encodeMatching G M ⊆ inputEdges G S := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hp
  apply (mem_inputEdges_encode G S e).mpr
  intro v hv
  exact hM (Finset.mem_biUnion.mpr ⟨e,he,hv⟩)

omit [DecidableRel G.Adj] in
theorem encoded_matching (M : GraphPairCapacity.MatchingState G) :
    SortedMatchingDoubling.IsMatching (encodeMatching G M) := by
  intro v a ha hav b hb hbv
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hb
  by_contra hne
  have hef : e ≠ f := fun h => hne (congrArg (encodeEmbedding G) h)
  have hve : v ∈ e.val.toFinset := by
    rw [← encode_endpoints G e]
    simpa [encodeEmbedding,SortedMatchingDoubling.Incident,eq_comm] using hav
  have hvf : v ∈ f.val.toFinset := by
    rw [← encode_endpoints G f]
    simpa [encodeEmbedding,SortedMatchingDoubling.Incident,eq_comm] using hbv
  exact (Finset.disjoint_left.mp (M.property he hf hef)) hve hvf

theorem encoded_score (w : G.edgeSet → ℚ) (d : Fin n → ℚ)
    (M : GraphPairCapacity.MatchingState G) :
    (∑ e ∈ encodeMatching G M, sortedWeight G w d e) =
      matchingValue G (modifiedWeight G w d) M := by
  simp only [encodeMatching,Finset.sum_map,matchingValue]
  apply Finset.sum_congr rfl
  intro e _
  exact sortedWeight_encode G w d e

/-- Decode by an actual finite map, with no enumeration of all matchings. -/
def decodeEmbedding (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) : {e // e ∈ M} ↪ G.edgeSet where
  toFun e := edgeAt G e.val (Finset.mem_filter.mp (hM e.property)).2.1
  inj' := by
    intro e f h
    apply Subtype.ext
    exact pairSym_injective (congrArg Subtype.val h)

theorem encode_decode (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (e : {p // p ∈ M}) :
    encode G (decodeEmbedding G S M hM e) = e.val := by
  apply pairSym_injective
  rw [pairSym_encode]
  rfl

def decodeEdges (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) : Finset G.edgeSet :=
  M.attach.map (decodeEmbedding G S M hM)

theorem decoded_matching (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    GraphPairCapacity.IsMatching G (decodeEdges G S M hM) := by
  intro e he f hf hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
  apply Finset.disjoint_left.mpr
  intro v hv hfv
  rw [← encode_endpoints,encode_decode] at hv hfv
  have ha' : SortedMatchingDoubling.Incident v a.val := by
    simpa [SortedMatchingDoubling.Incident,eq_comm] using hv
  have hb' : SortedMatchingDoubling.Incident v b.val := by
    simpa [SortedMatchingDoubling.Incident,eq_comm] using hfv
  have hab : a = b := Subtype.ext (hm v a.val a.property ha' b.val b.property hb')
  exact hne (congrArg (decodeEmbedding G S M hM) hab)

def decodeState (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    GraphPairCapacity.MatchingState G :=
  ⟨decodeEdges G S M hM,decoded_matching G S M hM hm⟩

theorem decoded_endpoints (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    endpoints G (decodeState G S M hM hm) ⊆ S := by
  intro v hv
  obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
  have hmem : encode G (decodeEmbedding G S M hM a) ∈ inputEdges G S := by
    rw [encode_decode]
    exact hM a.property
  exact (mem_inputEdges_encode G S _).mp hmem hve

theorem decoded_score (w : G.edgeSet → ℚ) (d : Fin n → ℚ)
    (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    matchingValue G (modifiedWeight G w d) (decodeState G S M hM hm) =
      ∑ e ∈ M, sortedWeight G w d e := by
  simp only [matchingValue,decodeState,decodeEdges,Finset.sum_map]
  calc
    _ = ∑ e ∈ M.attach, sortedWeight G w d e.val := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← sortedWeight_encode G w d (decodeEmbedding G S M hM e),encode_decode]
    _ = _ := Finset.sum_attach M (sortedWeight G w d)

/-- Concrete rational evaluator, with the actual finite graph as input. -/
def concreteValue (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  RationalOptionalMatching.value (inputEdges G S) (sortedWeight G w d)

theorem concreteValue_eq (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (S : Finset (Fin n)) :
    concreteValue G w d S = matchingOptimum G (modifiedWeight G w d) S := by
  obtain ⟨hatt,hub⟩ := RationalOptionalMatching.value_correct (inputEdges G S) (sortedWeight G w d)
  unfold concreteValue
  apply le_antisymm
  · obtain ⟨M,hMA,hM,he⟩ := hatt
    rw [← he,← decoded_score G w d S M hMA hM]
    exact matchingValue_le_optimum G _ S _ (decoded_endpoints G S M hMA hM)
  · obtain ⟨M,hM,he⟩ := matchingOptimum_attained G (modifiedWeight G w d) S
    rw [he,← encoded_score G w d M]
    exact hub _ (encoded_subset G S M hM) (encoded_matching G M)

def recoverState (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (S : Finset (Fin n)) :
    GraphPairCapacity.MatchingState G :=
  let A := inputEdges G S
  let u := sortedWeight G w d
  let h := RationalOptionalMatching.recover_correct A u
  decodeState G S (RationalOptionalMatching.recover A u).1 h.1 h.2.1

theorem recoverState_endpoints (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (S : Finset (Fin n)) :
    endpoints G (recoverState G w d S) ⊆ S := by
  unfold recoverState
  exact decoded_endpoints G _ _ _ _

theorem recoverState_score (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (S : Finset (Fin n)) :
    matchingValue G (modifiedWeight G w d) (recoverState G w d S) =
      matchingOptimum G (modifiedWeight G w d) S := by
  unfold recoverState
  dsimp only
  rw [decoded_score,(RationalOptionalMatching.recover_correct (inputEdges G S)
    (sortedWeight G w d)).2.2.1]
  exact concreteValue_eq G w d S

/-- The actual triangle-free message uses the concrete rational solver.
The equality is algebraic and holds without a triangle-free premise;
that premise is used to identify the matching maximum with PSD support. -/
def concreteMessage (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (p : Fin n)
    (t : Bool) (F0 F1 : Fin n → ℚ) : ℚ :=
  (∑ v ∈ B.erase p,F0 v) +
    concreteValue G w (fun v => if v = p then 0 else F1 v - F0 v)
      (if t then B else B.erase p)

theorem concreteMessage_eq (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (p : Fin n)
    (t : Bool) (F0 F1 : Fin n → ℚ) :
    concreteMessage G w B p t F0 F1 =
      TriangleFreeFastMessages.matchingBlockMessage G w B p t F0 F1 := by
  rw [concreteMessage,concreteValue_eq]
  rfl

/-- Exact recovery of the selected vertex state. The free parent is retained
when required, including the case in which the matching does not use it. -/
def selectState (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (p : Fin n)
    (t : Bool) (F0 F1 : Fin n → ℚ) : Finset (Fin n) :=
  let M := recoverState G w (fun v => if v = p then 0 else F1 v - F0 v)
    (if t then B else B.erase p)
  let E := M.val.biUnion (fun e => e.val.toFinset)
  if t then insert p E else E

theorem selectState_eq (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (p : Fin n)
    (t : Bool) (F0 F1 : Fin n → ℚ) :
    selectState G w B p t F0 F1 = selectedFromMatching G p t
      (recoverState G w (TriangleFreeFastMessages.parentCharge F0 F1 p)
        (stateDomain B p t)) := rfl

theorem selectState_mem (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ B) (t : Bool) (F0 F1 : Fin n → ℚ) :
    selectState G w B p t F0 F1 ∈ AllocationMessages.blockStates B p t := by
  rw [selectState_eq]
  exact selectedFromMatching_mem G B p hp t _ (recoverState_endpoints G w _ _)

/-- The concrete matching recovery satisfies the global backtracking
contract, with arbitrary signed rational input weights. -/
theorem selectState_correct (w : G.edgeSet → ℚ) {B : Finset (Fin n)}
    (hB : (GraphBlockGraphs.blockGraph G B).CliqueFree 3)
    (p : Fin n) (hp : p ∈ B) (t : Bool)
    (localValue : Finset (Fin n) → ℚ) (F0 F1 : Fin n → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) =
      GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    AllocationMessages.blockMessage B p hp t localValue F0 F1 =
      localValue (selectState G w B p t F0 F1) +
        ∑ v ∈ B.erase p,if v ∈ selectState G w B p t F0 F1 then F1 v else F0 v := by
  rw [selectState_eq]
  exact TriangleMatchingStateSelection.selectedFromMatching_correct G w hB p hp t
    localValue F0 F1 hlocal hfree _
    (recoverState_endpoints G w _ _) (recoverState_score G w _ _)

/-- Global numerical execution with the matching procedure substituted.
Only the book selected-value table remains an implementation parameter. -/
def runWithBookValues (w : G.edgeSet → ℚ)
    (hG : GraphClassAlgorithm.classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) : ℚ :=
  GraphComputedFastDP.runWithComputed G hG localValue
    (fun B p _ t F0 F1 => concreteMessage G w B p t F0 F1)

theorem runWithBookValues_eq_exactRun (w : G.edgeSet → ℚ)
    (hG : GraphClassAlgorithm.classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) :
    runWithBookValues G w hG localValue = GraphComputedFastDP.exactRun G w hG localValue := by
  unfold runWithBookValues GraphComputedFastDP.exactRun
  congr 1
  funext B p hp t F0 F1
  exact concreteMessage_eq G w B p t F0 F1

end UnifiedPSD.SortedGraphMatching

