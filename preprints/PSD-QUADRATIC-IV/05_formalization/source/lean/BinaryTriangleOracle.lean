import BinaryTriangleInput
import BinaryAllocationSquares

/-! # The closed polynomial binary oracle for triangle-free graph blocks

The three machines compute the local value, the rational squared matrix,
and an optimizing selected vertex mask. All matching decisions and
recovery are the concrete binary machine. A real matrix occurs only in
the imported correctness theorem for the returned incidence.
-/

namespace UnifiedPSD.BinaryTriangleOracle
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryFiniteBool BinaryGraphMask GraphMatchingMatrices SortedGraphMatching
open MatchingStateReduction TriangleFreeFastMessages

attribute [local irreducible] BinaryConcreteMatching.run BinaryMatrixIncidence.support
  BinaryMatrixIncidence.complete BinaryFiniteMasks.union BinaryFiniteMasks.singleton
  matchingInput chargedInput BinaryRationalMatching.selected state

noncomputable def record : Word → Word := BinaryConcreteMatching.run ∘ matchingInput
noncomputable def record_computes : PolyComputes record :=
  matchingInput_computes.comp BinaryConcreteMatching.run_computes
noncomputable def value : Word → Word := extractPrefix ∘ record
noncomputable def value_computes : PolyComputes value := record_computes.comp extractPrefix_computes
noncomputable def squares : Word → Word := BinaryMatrixIncidence.complete ∘ discardPrefix ∘ record
noncomputable def squares_computes : PolyComputes squares :=
  (record_computes.comp discardPrefix_computes).comp BinaryMatrixIncidence.complete_computes

noncomputable def chargedRecord : Word → Word := BinaryConcreteMatching.run ∘ chargedInput
noncomputable def chargedRecord_computes : PolyComputes chargedRecord :=
  chargedInput_computes.comp BinaryConcreteMatching.run_computes
noncomputable def endpointsWord : Word → Word := BinaryMatrixIncidence.support ∘ discardPrefix ∘ chargedRecord
noncomputable def endpointsWord_computes : PolyComputes endpointsWord :=
  (chargedRecord_computes.comp discardPrefix_computes).comp BinaryMatrixIncidence.support_computes
noncomputable def select (x : Word) : Word := if decodeBit (stateWord x) then
  BinaryFiniteMasks.union (pairBits (endpointsWord x,
    BinaryFiniteMasks.singleton (pairBits (endpointsWord x,parentWord x))))
  else endpointsWord x
noncomputable def select_computes : PolyComputes select :=
  (readBit_computes stateWord_computes).cond
    ((endpointsWord_computes.pair ((endpointsWord_computes.pair parentWord_computes).comp
      BinaryFiniteMasks.singleton_computes)).comp BinaryFiniteMasks.union_computes)
    endpointsWord_computes

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)

theorem value_contract :
    BinaryAllocationStep.ValueContract (context G w) value (localValue G w) := by
  intro B S
  rw [value,record,Function.comp_apply,Function.comp_apply,matchingInput_input,
    BinaryConcreteMatching.run_input,extractPrefix_pairBits]
  rfl

theorem squares_contract :
    BinaryAllocationSquares.Contract (context G w) squares (localSquares G w) := by
  intro B S
  rw [squares,record,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    matchingInput_input,BinaryConcreteMatching.run_input,discardPrefix_pairBits]
  exact BinaryMatrixIncidence.complete_input (BinaryOptionalEncoding.maskMatrix
    (BinaryRationalMatching.selected (inputEdges G S) (sortedWeight G w (fun _ => 0))))

theorem endpointsWord_input (B : Finset (Fin n)) (p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    endpointsWord (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      maskCode (endpoints G (state G w (parentCharge F0 F1 p) (stateDomain B p t))) := by
  rw [endpointsWord,chargedRecord,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    chargedInput_input,BinaryConcreteMatching.run_input,discardPrefix_pairBits]
  have hs := BinaryMatrixIncidence.support_input (BinaryOptionalEncoding.maskMatrix
    (BinaryRationalMatching.selected (inputEdges G (stateDomain B p t))
      (sortedWeight G w (parentCharge F0 F1 p))))
  have hv := rowSupport_maskMatrix
    (BinaryRationalMatching.selected (inputEdges G (stateDomain B p t))
      (sortedWeight G w (parentCharge F0 F1 p)))
  refine hs.trans ?_
  apply congrArg maskCode
  unfold state
  rw [endpoints_decoded]
  ext i
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using Finset.ext_iff.mp hv i

theorem selector_contract :
    BinaryAllocationStep.SelectorContract (context G w) select (selector G w) := by
  intro B p hp t F0 F1
  rw [select,endpointsWord_input]
  have hs : stateWord (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) = [t] := by
    simp only [stateWord,Function.comp_apply,BinaryAllocationStep.selectorInput,
      extractPrefix_pairBits,discardPrefix_pairBits]
  have hpw : parentWord (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) = p.val.bits := by
    simp only [parentWord,Function.comp_apply,BinaryAllocationStep.selectorInput,
      extractPrefix_pairBits,discardPrefix_pairBits]
  rw [hs,decodeBit_single,hpw]
  cases t
  · rfl
  · simp only [ite_true,BinaryFiniteMasks.singleton_input,BinaryFiniteMasks.union_input,
      Finset.union_singleton,selector,selectedFromMatching]

end UnifiedPSD.BinaryTriangleOracle
