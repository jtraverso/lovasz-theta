import BinaryGraphMask
import BinaryGraphConnectivity
import GraphMaskedConnectivity
import ComputableBlockEnumeration

/-! # Polynomial binary vertex-deletion and inseparability tests

Connectivity is the checked residual-search machine. Deleting a vertex is
a Boolean mask update on the original dimension, so no subtype enumeration
or external connectivity oracle enters the program.
-/

namespace UnifiedPSD.BinaryBlockInseparability

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool GraphBlockGraphs ComputableBlockEnumeration

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run RationalMatrix.getEntry BinaryGraphMask.run BinaryGraphConnectivity.run

variable {n : ℕ}

def input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v : Fin n) : Word :=
  pairBits (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S,
    pairBits (u.val.bits,v.val.bits))

def graphData : Word → Word := extractPrefix
def matrixData : Word → Word := extractPrefix ∘ graphData
def maskData : Word → Word := discardPrefix ∘ graphData
def left : Word → Word := extractPrefix ∘ discardPrefix
def right : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def graphData_computes : PolyComputes graphData := extractPrefix_computes
noncomputable def matrixData_computes : PolyComputes matrixData := graphData_computes.comp extractPrefix_computes
noncomputable def maskData_computes : PolyComputes maskData := graphData_computes.comp discardPrefix_computes
noncomputable def left_computes : PolyComputes left := discardPrefix_computes.comp extractPrefix_computes
noncomputable def right_computes : PolyComputes right := discardPrefix_computes.comp discardPrefix_computes

noncomputable def connected (x : Word) : Bool :=
  decodeBit (BinaryGraphConnectivity.run
    (pairBits (BinaryGraphMask.run (graphData x),discardPrefix x)))
noncomputable def connected_computes : PolyComputes (fun x => [connected x]) :=
  readBit_computes (((graphData_computes.comp BinaryGraphMask.run_computes).pair
    discardPrefix_computes).comp BinaryGraphConnectivity.run_computes)

@[simp] theorem connected_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v : Fin n) :
    connected (input G S u v) =
      FiniteConnectivityAlgorithm.connectedTest (blockGraph G S) u v := by
  simp only [connected, input, graphData, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryGraphMask.run_graph]
  rw [show pairBits (RationalMatrix.encode (GraphResidualConnectivity.capacity (blockGraph G S)),
      pairBits (u.val.bits,v.val.bits)) =
      BinaryGraphConnectivity.input (GraphResidualConnectivity.capacity (blockGraph G S)) u v from rfl]
  rw [BinaryGraphConnectivity.run_graph, decodeBit_single]

noncomputable def endpointMember (which : Word → Word) (x : Word) : Bool :=
  BinaryGraphMask.member (pairBits (maskData x,which x))
noncomputable def endpointMember_computes {which : Word → Word} (hw : PolyComputes which) :
    PolyComputes (fun x => [endpointMember which x]) :=
  (maskData_computes.pair hw).comp BinaryGraphMask.member_computes

/-- A deletion scan item is `pair(query, deletedVertex)`. -/
noncomputable def deletedMask (x : Word) : Word :=
  BinaryGraphMask.erase (pairBits (maskData (extractPrefix x),discardPrefix x))
noncomputable def deletedMask_computes : PolyComputes deletedMask :=
  ((extractPrefix_computes.comp maskData_computes).pair discardPrefix_computes).comp
    BinaryGraphMask.erase_computes

noncomputable def deletedQuery (x : Word) : Word :=
  pairBits (pairBits (matrixData (extractPrefix x),deletedMask x),
    discardPrefix (extractPrefix x))
noncomputable def deletedQuery_computes : PolyComputes deletedQuery :=
  ((extractPrefix_computes.comp matrixData_computes).pair deletedMask_computes).pair
    (extractPrefix_computes.comp discardPrefix_computes)

@[simp] theorem deletedQuery_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v c : Fin n) :
    deletedQuery (pairBits (input G S u v,c.val.bits)) = input G (S.erase c) u v := by
  simp only [deletedQuery, deletedMask, input, matrixData, graphData, maskData,
    BinaryGraphMask.input, Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryGraphMask.erase_input]

noncomputable def deletionFlag (x : Word) : Bool :=
  !(BinaryGraphMask.member (pairBits (maskData (extractPrefix x),discardPrefix x))) ||
    wordEq (pairBits (left (extractPrefix x),discardPrefix x)) ||
    wordEq (pairBits (right (extractPrefix x),discardPrefix x)) || connected (deletedQuery x)
noncomputable def deletionFlag_computes : PolyComputes (fun x => [deletionFlag x]) :=
  or_computes (or_computes (or_computes
    (not_computes (((extractPrefix_computes.comp maskData_computes).pair
      discardPrefix_computes).comp BinaryGraphMask.member_computes))
    (((extractPrefix_computes.comp left_computes).pair discardPrefix_computes).comp wordEq_computes))
    (((extractPrefix_computes.comp right_computes).pair discardPrefix_computes).comp wordEq_computes))
    (deletedQuery_computes.comp connected_computes)

@[simp] theorem deletionFlag_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v c : Fin n) :
    deletionFlag (pairBits (input G S u v,c.val.bits)) =
      (!decide (c ∈ S) || decide (u = c) || decide (v = c) ||
        FiniteConnectivityAlgorithm.connectedTest (blockGraph G (S.erase c)) u v) := by
  rw [deletionFlag,deletedQuery_input,connected_input]
  simp only [input, maskData, graphData,
    left, right, BinaryGraphMask.input, Function.comp_apply, extractPrefix_pairBits,
    discardPrefix_pairBits, BinaryGraphMask.member_maskCode, wordEq_pair, BinaryGraphMask.bits_eq_iff]

noncomputable def deletion (x : Word) : Bool :=
  BinaryFiniteBool.all deletionFlag (pairBits (x,Indices.run (matrixData x)))
noncomputable def deletion_computes : PolyComputes (fun x => [deletion x]) :=
  (id_computes.pair (matrixData_computes.comp Indices.run_computes)).comp
    (all_computes deletionFlag_computes)

theorem deletion_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) :
    deletion (input G S u v) = deletionTest G S u v hu hv := by
  apply Bool.eq_iff_iff.mpr
  simp only [deletion, input, matrixData, graphData, BinaryGraphMask.input,
    Function.comp_apply, extractPrefix_pairBits, RationalMatrix.encode, indices_ofFn,
    all_encode, List.all_eq_true, List.forall_mem_ofFn_iff]
  change (∀ (c : Fin n), deletionFlag (pairBits (input G S u v,c.val.bits)) = true) ↔ _
  rw [deletionTest_eq_true]
  simp only [deletionFlag_input, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, FiniteConnectivityAlgorithm.connectedTest_eq_true]
  constructor
  · intro h c hc huc hvc
    have hr := (h c).resolve_left (by tauto)
    exact (GraphMaskedConnectivity.reachable_iff G (S.erase c)
      (Finset.mem_erase.mpr ⟨huc,hu⟩) (Finset.mem_erase.mpr ⟨hvc,hv⟩)).mp hr
  · intro h c
    by_cases hc : c ∈ S
    · by_cases huc : u = c
      · exact Or.inl (Or.inl (Or.inr huc))
      · by_cases hvc : v = c
        · exact Or.inl (Or.inr hvc)
        · exact Or.inr ((GraphMaskedConnectivity.reachable_iff G (S.erase c)
            (Finset.mem_erase.mpr ⟨huc,hu⟩) (Finset.mem_erase.mpr ⟨hvc,hv⟩)).mpr
              (h c hc huc hvc))
    · exact Or.inl (Or.inl (Or.inl hc))

noncomputable def inseparable (x : Word) : Bool :=
  endpointMember left x && endpointMember right x && connected x && deletion x
noncomputable def inseparable_computes : PolyComputes (fun x => [inseparable x]) :=
  and_computes (and_computes (and_computes (endpointMember_computes left_computes)
    (endpointMember_computes right_computes)) connected_computes) deletion_computes

theorem inseparable_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v : Fin n) :
    inseparable (input G S u v) = inseparableTest G S u v := by
  have hleft : endpointMember left (input G S u v) = decide (u ∈ S) := by
    simp only [endpointMember, input, maskData, graphData, left, BinaryGraphMask.input,
      Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMask.member_maskCode]
  have hright : endpointMember right (input G S u v) = decide (v ∈ S) := by
    simp only [endpointMember, input, maskData, graphData, right, BinaryGraphMask.input,
      Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMask.member_maskCode]
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simp only [inseparable, hleft, hright, hu, hv, decide_true, Bool.true_and,
        connected_input, deletion_input G S u v hu hv, inseparableTest, dite_true]
      rw [GraphMaskedConnectivity.connected_eq G S hu hv]
    · simp [inseparable, hleft, hright, hv, inseparableTest]
  · simp [inseparable, hleft, hu, inseparableTest]

end UnifiedPSD.BinaryBlockInseparability
