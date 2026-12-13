import BinaryAllocationForward

/-! # Polynomial binary allocation driver with explicit selected-set output

The forward machine records the local choices; the replay machine returns
an explicit block-assignment list and its used-vertex mask. The output also
contains the exact rational optimum. No PSD matrix is an input or a stored
state of this program.
-/

namespace UnifiedPSD.BinaryAllocationDriver
open scoped BigOperators
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask MaterializedAllocationDriver ConstructiveAllocationDP
open RationalHeightBounds BlockAllocationDP

attribute [local irreducible] WordList.mapWith WordList.Indices.run
  BinaryAllocationForward.run BinaryAllocationReplay.run

variable {n : ℕ}

noncomputable def zeroMask (row : Word) : Word :=
  mapWith (fun _ => [false]) (pairBits ([],Indices.run row))
noncomputable def zeroMask_computes : PolyComputes zeroMask :=
  ((const_computes []).pair Indices.run_computes).comp (mapWith_computes (const_computes [false]))

theorem zeroMask_row (F : Fin n → ℚ) : zeroMask (RationalMatrix.rowEncode F) = maskCode (∅ : Finset (Fin n)) := by
  simp only [zeroMask,RationalMatrix.rowEncode_eq,indices_ofFn,mapWith_ofFn,maskCode,
    Finset.notMem_empty,decide_false]

def stackWord : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def stackWord_computes : PolyComputes stackWord := discardPrefix_computes.comp discardPrefix_computes
noncomputable def replayInput (state : Word) : Word :=
  Fold.pack (stackWord state) [] (pairBits ([],zeroMask (extractPrefix state)))
noncomputable def replayInput_computes : PolyComputes replayInput :=
  Fold.pack_computes stackWord_computes (const_computes [])
    ((const_computes []).pair (extractPrefix_computes.comp zeroMask_computes))

theorem replayInput_state (state : ForwardState (Fin n)) :
    replayInput (BinaryAllocationStep.stateCode state) = BinaryAllocationReplay.input state.stack := by
  simp only [replayInput,stackWord,BinaryAllocationStep.stateCode,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,zeroMask_row,BinaryAllocationReplay.input,
    BinaryAllocationReplay.stateCode,List.map_nil,WordList.encode]

def outputCode (result : ℚ × ReplayState (Fin n)) : Word :=
  pairBits (BinaryRational.encode result.1,BinaryAllocationReplay.stateCode result.2)

noncomputable def finish (state : Word) : Word :=
  pairBits (RationalArray.sumWords (extractPrefix state),BinaryAllocationReplay.run (replayInput state))
noncomputable def finish_computes : PolyComputes finish :=
  (extractPrefix_computes.comp RationalArray.sumWords_computes).pair
    (replayInput_computes.comp BinaryAllocationReplay.run_computes)

theorem finish_state (state : ForwardState (Fin n)) :
    finish (BinaryAllocationStep.stateCode state) =
      outputCode (∑ v,state.free v,replay state.stack) := by
  simp only [finish,BinaryAllocationStep.stateCode,extractPrefix_pairBits]
  change pairBits (RationalArray.sumWords (RationalMatrix.rowEncode state.free),
    BinaryAllocationReplay.run (replayInput (BinaryAllocationStep.stateCode state))) = _
  rw [replayInput_state,BinaryAllocationReplay.run_input]
  simp only [RationalMatrix.rowEncode,RationalArray.sumWords_encode,List.sum_ofFn,outputCode]

noncomputable def run (select value : Word → Word) : Word → Word :=
  finish ∘ BinaryAllocationForward.run select value
noncomputable def run_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (run select value) :=
  (BinaryAllocationForward.run_computes hs hv).comp finish_computes

theorem run_graph_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : GraphClassAlgorithm.classTest G = true)
    (schedule : Schedule (FiniteBlockDecomposition.blocks G Finset.univ))
    (ctx : Word) (select value : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hs : BinaryAllocationStep.SelectorContract ctx select selector)
    (hv : BinaryAllocationStep.ValueContract ctx value localValue)
    (hlocal : ∀ B ∈ FiniteBlockDecomposition.blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hselector : SelectorCorrect (FiniteBlockDecomposition.blocks G Finset.univ) localValue selector)
    (hw : ∀ e,BitsBound (w e) (BinaryAllocationForward.input ctx (scheduleList schedule)).length) :
    run select value (BinaryAllocationForward.input ctx (scheduleList schedule)) =
      outputCode (output localValue selector (scheduleList schedule) (fun _ => 0) (fun _ => 0)) := by
  rw [run,Function.comp_apply,
    BinaryAllocationForward.run_graph_input G w hG schedule ctx select value selector localValue hs hv hlocal hselector hw,
    finish_state]
  rfl

end UnifiedPSD.BinaryAllocationDriver
