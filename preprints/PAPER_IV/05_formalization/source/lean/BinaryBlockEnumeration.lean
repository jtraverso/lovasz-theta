import BinaryBlockInseparability
import BinaryGraphQuery
import BinaryWordLists
import ListBlockSchedule

/-! # Polynomial binary enumeration of canonical blocks

The output is an n-by-n table of vertex masks. Each ordered input edge
supplies its computed block; inactive slots contain the empty mask. The
set of nonempty represented masks is exactly the canonical block family.
Repeated masks need no powerset enumeration and can be erased together.
-/

namespace UnifiedPSD.BinaryBlockEnumeration

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryBlockInseparability ComputableBlockEnumeration

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run RationalMatrix.getEntry

variable {n : ℕ}

/-- An edge-mask scan item is `pair(query(a,b), vertex)`. -/
noncomputable def endpointQuery (which : Word → Word) (x : Word) : Word :=
  pairBits (graphData (extractPrefix x),pairBits (which (extractPrefix x),discardPrefix x))
noncomputable def endpointQuery_computes {which : Word → Word} (hw : PolyComputes which) :
    PolyComputes (endpointQuery which) :=
  (extractPrefix_computes.comp graphData_computes).pair
    ((extractPrefix_computes.comp hw).pair discardPrefix_computes)

@[simp] theorem endpointQuery_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b v : Fin n) :
    endpointQuery left (pairBits (input G S a b,v.val.bits)) = input G S a v ∧
      endpointQuery right (pairBits (input G S a b,v.val.bits)) = input G S b v := by
  simp only [endpointQuery, input, graphData, left, right, Function.comp_apply,
    extractPrefix_pairBits, discardPrefix_pairBits, and_self]

noncomputable def vertexFlag (x : Word) : Bool :=
  BinaryGraphMask.member (pairBits (maskData (extractPrefix x),discardPrefix x)) &&
    inseparable (endpointQuery left x) && inseparable (endpointQuery right x)
noncomputable def vertexFlag_computes : PolyComputes (fun x => [vertexFlag x]) :=
  and_computes (and_computes
    (((extractPrefix_computes.comp maskData_computes).pair discardPrefix_computes).comp
      BinaryGraphMask.member_computes)
    ((endpointQuery_computes left_computes).comp inseparable_computes))
    ((endpointQuery_computes right_computes).comp inseparable_computes)

@[simp] theorem vertexFlag_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b v : Fin n) :
    vertexFlag (pairBits (input G S a b,v.val.bits)) =
      (decide (v ∈ S) && inseparableTest G S a v && inseparableTest G S b v) := by
  rw [vertexFlag, (endpointQuery_input G S a b v).1,
    (endpointQuery_input G S a b v).2, inseparable_input, inseparable_input]
  simp only [input, maskData, graphData, BinaryGraphMask.input, Function.comp_apply,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMask.member_maskCode]

noncomputable def edgeMask (x : Word) : Word :=
  mapWith (fun y => [vertexFlag y]) (pairBits (x,Indices.run (matrixData x)))
noncomputable def edgeMask_computes : PolyComputes edgeMask :=
  (id_computes.pair (matrixData_computes.comp Indices.run_computes)).comp
    (mapWith_computes vertexFlag_computes)

@[simp] theorem edgeMask_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) :
    edgeMask (input G S a b) = BinaryGraphMask.maskCode (computedEdgeBlock G S a b) := by
  simp only [edgeMask, input, matrixData, graphData, BinaryGraphMask.input,
    Function.comp_apply, extractPrefix_pairBits, RationalMatrix.encode, indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n =>
    [vertexFlag (pairBits (input G S a b,v.val.bits))])) = _
  unfold BinaryGraphMask.maskCode
  apply congrArg WordList.encode
  apply congrArg List.ofFn
  funext v
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [vertexFlag_input, computedEdgeBlock, Finset.mem_filter,
    decide_eq_true_eq, Bool.and_eq_true]
  tauto

noncomputable def zeroMask (x : Word) : Word :=
  mapWith (fun _ => [false]) (pairBits ([],Indices.run (matrixData x)))
noncomputable def zeroMask_computes : PolyComputes zeroMask :=
  ((const_computes []).pair (matrixData_computes.comp Indices.run_computes)).comp
    (mapWith_computes (const_computes [false]))

@[simp] theorem zeroMask_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) :
    zeroMask (input G S a b) = BinaryGraphMask.maskCode (∅ : Finset (Fin n)) := by
  simp only [zeroMask, input, matrixData, graphData, BinaryGraphMask.input,
    Function.comp_apply, extractPrefix_pairBits, RationalMatrix.encode, indices_ofFn,
    mapWith_ofFn, BinaryGraphMask.maskCode, Finset.notMem_empty, decide_false]

noncomputable def active (x : Word) : Bool :=
  endpointMember left x && endpointMember right x && BinaryGraphQuery.adjacent x
noncomputable def active_computes : PolyComputes (fun x => [active x]) :=
  and_computes (and_computes (endpointMember_computes left_computes)
    (endpointMember_computes right_computes)) BinaryGraphQuery.adjacent_computes

@[simp] theorem active_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) :
    active (input G S a b) = decide (a ∈ S ∧ b ∈ S ∧ G.Adj a b) := by
  have ha := BinaryGraphQuery.adjacent_graph G S a b
  change BinaryGraphQuery.adjacent (input G S a b) = decide (G.Adj a b) at ha
  rw [active,ha]
  apply Bool.eq_iff_iff.mpr
  simp only [endpointMember, input, maskData, graphData, left, right,
    BinaryGraphMask.input, Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryGraphMask.member_maskCode,Bool.and_eq_true,decide_eq_true_eq]
  tauto

def slotSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  if a ∈ S ∧ b ∈ S ∧ G.Adj a b then computedEdgeBlock G S a b else ∅

noncomputable def slot (x : Word) : Word := if active x then edgeMask x else zeroMask x
noncomputable def slot_computes : PolyComputes slot :=
  active_computes.cond edgeMask_computes zeroMask_computes

@[simp] theorem slot_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a b : Fin n) :
    slot (input G S a b) = BinaryGraphMask.maskCode (slotSet G S a b) := by
  simp only [slot, active_input, edgeMask_input, zeroMask_input, slotSet, decide_eq_true_eq]
  split_ifs <;> rfl

/-- Reassociate `pair(pair(context,a),b)` into the query format. -/
def query (x : Word) : Word :=
  pairBits (extractPrefix (extractPrefix x),
    pairBits (discardPrefix (extractPrefix x),discardPrefix x))
noncomputable def query_computes : PolyComputes query :=
  (extractPrefix_computes.comp extractPrefix_computes).pair
    ((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes)

noncomputable def row (x : Word) : Word :=
  mapWith (slot ∘ query) (pairBits (x,Indices.run (extractPrefix (extractPrefix x))))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp
    Indices.run_computes)).comp (mapWith_computes (query_computes.comp slot_computes))

@[simp] theorem row_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a : Fin n) :
    row (pairBits (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S,a.val.bits)) =
      WordList.encode (List.ofFn (fun b : Fin n => BinaryGraphMask.maskCode (slotSet G S a b))) := by
  simp only [row, BinaryGraphMask.input, extractPrefix_pairBits, RationalMatrix.encode,
    indices_ofFn, mapWith_ofFn, Function.comp_apply, query, discardPrefix_pairBits]
  change WordList.encode (List.ofFn (fun b : Fin n => slot (input G S a b))) = _
  simp only [slot_input]

noncomputable def run (x : Word) : Word :=
  mapWith row (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes row_computes)

def tableCode (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : Word :=
  WordList.encode (List.ofFn (fun a : Fin n => WordList.encode
    (List.ofFn (fun b : Fin n => BinaryGraphMask.maskCode (slotSet G S a b)))))

@[simp] theorem run_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    run (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S) = tableCode G S := by
  simp only [run, BinaryGraphMask.input, extractPrefix_pairBits, RationalMatrix.encode,
    indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun a : Fin n => row
    (pairBits (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S,a.val.bits)))) = _
  simp only [row_input, tableCode]

def represented (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).image (fun p => slotSet G S p.1 p.2)).erase ∅

/-- Exactly the canonical block family, represented by at most n² mask slots. -/
theorem represented_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    represented G S = computedBlocks G S := by
  ext B
  constructor
  · intro hB
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hB
    obtain ⟨⟨a,b⟩,_,he⟩ := Finset.mem_image.mp hmem
    have hactive : a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
      by_contra h
      simp only [slotSet,h,ite_false] at he
      exact hne he.symm
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hactive.1,hactive.2.1⟩,
      hactive.2.2⟩,?_⟩
    simpa only [slotSet,hactive,and_self,ite_true] using he
  · intro hB
    have hne : B ≠ ∅ := by
      have hb := (FiniteBlockDecomposition.mem_blocks_iff.mp
        (computedBlocks_eq G S ▸ hB)).2.1
      intro h
      simp only [h,Finset.card_empty] at hb
      omega
    obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.mem_image.mp hB
    obtain ⟨hab,hAdj⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply Finset.mem_erase.mpr
    refine ⟨hne,Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,?_⟩⟩
    simpa only [slotSet,ha,hb,hAdj,and_self,ite_true] using he

theorem represented_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (represented G S).card ≤ n*n := by
  apply Finset.card_erase_le.trans
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun p => slotSet G S p.1 p.2)
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h

def candidateList (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    List (Finset (Fin n)) :=
  (List.ofFn (fun a : Fin n => List.ofFn (fun b : Fin n => slotSet G S a b))).flatten

theorem candidate_family (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ListBlockSchedule.family (candidateList G S) = computedBlocks G S := by
  rw [← represented_eq]
  ext B
  simp [ListBlockSchedule.family,candidateList,represented,Prod.exists]

theorem candidate_length (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (candidateList G S).length = n*n := by
  simp [candidateList,List.length_flatten,List.map_ofFn,Function.comp_def]

noncomputable def flat (x : Word) : Word := BinaryWordLists.flatten (run x)
noncomputable def flat_computes : PolyComputes flat :=
  run_computes.comp BinaryWordLists.flatten_computes

theorem flat_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    flat (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S) =
      WordList.encode ((candidateList G S).map BinaryGraphMask.maskCode) := by
  rw [flat,run_input]
  have h := BinaryWordLists.flatten_lists
    (List.ofFn (fun a : Fin n => List.ofFn
      (fun b : Fin n => BinaryGraphMask.maskCode (slotSet G S a b))))
  simpa only [List.map_ofFn,tableCode,candidateList,List.map_flatten,Function.comp_def] using h

end UnifiedPSD.BinaryBlockEnumeration
