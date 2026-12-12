import BinaryAllocationSquares
import BinaryListSchedule
import BookPaddedWeights

/-! # The complete binary graph allocation pipeline

The input is the graph's zero-one capacity matrix and its rational weight
matrix. The machine computes the block schedule, initializes the rational
states, executes and replays the allocation program, and assembles the
global squared matrix from the recovered assignment table. Local machine
contracts are fixed to their concrete implementations in the final graph
optimizer module.
-/

namespace UnifiedPSD.BinaryGlobalAllocation

open scoped BigOperators
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryGraphMask MaterializedAllocationDriver ConstructiveAllocationDP
open BlockAllocationDP BlockAllocationStates FiniteBlockDecomposition GraphRationality GraphAllocation
open RationalHeightBounds

abbrev Word := List Bool
attribute [local irreducible] WordList.mapWith WordList.Indices.run
  BinaryListSchedule.runGraph BinaryAllocationDriver.run BinaryAllocationSquares.run

variable {n : ℕ}

/-- The immutable shared context of every local value, choice and output query. -/
def input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) : Word :=
  pairBits (RationalMatrix.encode (GraphResidualConnectivity.capacity G),
    RationalMatrix.encode (BookPaddedWeights.edgeWeight G w))

def adjacency : Word → Word := extractPrefix
def weights : Word → Word := discardPrefix
noncomputable def adjacency_computes : PolyComputes adjacency := extractPrefix_computes
noncomputable def weights_computes : PolyComputes weights := discardPrefix_computes

noncomputable def indices : Word → Word := Indices.run ∘ adjacency
noncomputable def indices_computes : PolyComputes indices := adjacency_computes.comp Indices.run_computes
theorem indices_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    indices (input G w) = encode (List.ofFn (fun v : Fin n => v.val.bits)) := by
  simp only [indices,Function.comp_apply,adjacency,input,extractPrefix_pairBits,
    RationalMatrix.encode,indices_ofFn]

noncomputable def fullMask (x : Word) : Word := mapWith (fun _ => [true]) (pairBits ([],indices x))
noncomputable def fullMask_computes : PolyComputes fullMask :=
  ((const_computes []).pair indices_computes).comp (mapWith_computes (const_computes [true]))
theorem fullMask_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    fullMask (input G w) = maskCode (Finset.univ : Finset (Fin n)) := by
  simp only [fullMask,indices_input,mapWith_ofFn,maskCode,Finset.mem_univ,decide_true]

noncomputable def zeroRow (x : Word) : Word :=
  mapWith (fun _ => BinaryRational.encode 0) (pairBits ([],indices x))
noncomputable def zeroRow_computes : PolyComputes zeroRow :=
  ((const_computes []).pair indices_computes).comp
    (mapWith_computes (const_computes (BinaryRational.encode 0)))
theorem zeroRow_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    zeroRow (input G w) = RationalMatrix.rowEncode (fun _ : Fin n => 0) := by
  simp only [zeroRow,indices_input,mapWith_ofFn,RationalMatrix.rowEncode_eq]

noncomputable def initial (x : Word) : Word := pairBits (zeroRow x,pairBits (zeroRow x,[]))
noncomputable def initial_computes : PolyComputes initial :=
  zeroRow_computes.pair (zeroRow_computes.pair (const_computes []))
theorem initial_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    initial (input G w) = BinaryAllocationStep.stateCode (BinaryAllocationForward.initial (n:=n)) := by
  simp only [initial,zeroRow_input,BinaryAllocationStep.stateCode,BinaryAllocationForward.initial,
    List.map_nil,WordList.encode]

noncomputable def scheduleInput (x : Word) : Word := pairBits (adjacency x,fullMask x)
noncomputable def scheduleInput_computes : PolyComputes scheduleInput :=
  adjacency_computes.pair fullMask_computes
theorem scheduleInput_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    scheduleInput (input G w) = BinaryGraphMask.input (GraphResidualConnectivity.capacity G) Finset.univ := by
  rw [scheduleInput,fullMask_input]
  simp only [adjacency,input,extractPrefix_pairBits,BinaryGraphMask.input]

noncomputable def schedule : Word → Word := BinaryListSchedule.runGraph ∘ scheduleInput
noncomputable def schedule_computes : PolyComputes schedule :=
  scheduleInput_computes.comp BinaryListSchedule.runGraph_computes

noncomputable def prepared (x : Word) : Word := Fold.pack (schedule x) x (initial x)
noncomputable def prepared_computes : PolyComputes prepared :=
  Fold.pack_computes schedule_computes id_computes initial_computes

theorem prepared_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    ∃ sched : Schedule (blocks G Finset.univ),
      prepared (input G w) = BinaryAllocationForward.input (input G w) (scheduleList sched) := by
  obtain ⟨sched,hs⟩ := BinaryListSchedule.runGraph_correct G Finset.univ
  refine ⟨sched,?_⟩
  rw [prepared,schedule,Function.comp_apply,scheduleInput_input,hs,initial_input]
  rw [MaterializedAllocationDriver.scheduleList_fin]
  rfl

theorem matrix_entry_length (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (BinaryRational.encode (A i j)).length ≤ (RationalMatrix.encode A).length := by
  have hrow := length_member_le_encode (List.mem_ofFn.mpr ⟨j,rfl⟩ :
    BinaryRational.encode (A i j) ∈ List.ofFn (fun k => BinaryRational.encode (A i k)))
  have hmat := length_member_le_encode (List.mem_ofFn.mpr ⟨i,rfl⟩ :
    RationalMatrix.rowEncode (A i) ∈ List.ofFn (fun k => RationalMatrix.rowEncode (A k)))
  rw [←RationalMatrix.rowEncode_eq] at hrow
  exact hrow.trans hmat

theorem edgeWeight_edge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (e : G.edgeSet) :
    BookPaddedWeights.edgeWeight G w (GraphPoissonAllocation.edgeLeft G e)
      (GraphPoissonAllocation.edgeRight G e) = w e := by
  rw [BookPaddedWeights.edgeWeight,dite_eq_left (GraphPoissonAllocation.edge_adj G e)]
  congr 1
  apply Subtype.ext
  exact GraphPoissonAllocation.edge_rep G e

/-- The original input, not an external bit budget, controls every weight. -/
theorem input_weight_bits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (e : G.edgeSet) : BitsBound (w e) (input G w).length := by
  have h := BinaryRational.input_height (w e)
  change BitsBound (w e) (BinaryRational.encode (w e)).length at h
  have hm := matrix_entry_length (BookPaddedWeights.edgeWeight G w)
    (GraphPoissonAllocation.edgeLeft G e) (GraphPoissonAllocation.edgeRight G e)
  rw [edgeWeight_edge G w e] at hm
  apply h.mono (hm.trans ?_)
  rw [input,pairBits_length]
  dsimp only
  omega

theorem forward_weight_bits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (steps : List (Step (Fin n))) (e : G.edgeSet) :
    BitsBound (w e) (BinaryAllocationForward.input (input G w) steps).length := by
  apply (input_weight_bits G w e).mono
  rw [BinaryAllocationForward.input,Fold.length_pack]
  omega

noncomputable def driver (select value : Word → Word) : Word → Word :=
  BinaryAllocationDriver.run select value ∘ prepared
noncomputable def driver_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (driver select value) :=
  prepared_computes.comp (BinaryAllocationDriver.run_computes hs hv)

noncomputable def attach (select value : Word → Word) (x : Word) : Word :=
  pairBits (x,driver select value x)
noncomputable def attach_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (attach select value) :=
  id_computes.pair (driver_computes hs hv)

def storedContext : Word → Word := extractPrefix
def storedValue : Word → Word := extractPrefix ∘ discardPrefix
def storedReplay : Word → Word := discardPrefix ∘ discardPrefix
def storedTable : Word → Word := extractPrefix ∘ storedReplay
noncomputable def storedContext_computes : PolyComputes storedContext := extractPrefix_computes
noncomputable def storedValue_computes : PolyComputes storedValue := discardPrefix_computes.comp extractPrefix_computes
noncomputable def storedReplay_computes : PolyComputes storedReplay := discardPrefix_computes.comp discardPrefix_computes
noncomputable def storedTable_computes : PolyComputes storedTable := storedReplay_computes.comp extractPrefix_computes

def squaresInput (x : Word) : Word :=
  pairBits (pairBits (storedContext x,storedTable x),adjacency (storedContext x))
noncomputable def squaresInput_computes : PolyComputes squaresInput :=
  (storedContext_computes.pair storedTable_computes).pair
    (storedContext_computes.comp adjacency_computes)

def outputCode (result : ℚ × ReplayState (Fin n)) (Q : Matrix (Fin n) (Fin n) ℚ) : Word :=
  pairBits (BinaryRational.encode result.1,pairBits (RationalMatrix.encode Q,
    BinaryAllocationReplay.stateCode result.2))

noncomputable def finish (localMachine : Word → Word) (x : Word) : Word :=
  pairBits (storedValue x,pairBits (BinaryAllocationSquares.run localMachine (squaresInput x),storedReplay x))
noncomputable def finish_computes {localMachine : Word → Word} (hl : PolyComputes localMachine) :
    PolyComputes (finish localMachine) :=
  storedValue_computes.pair ((squaresInput_computes.comp (BinaryAllocationSquares.run_computes hl)).pair
    storedReplay_computes)

theorem finish_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (result : ℚ × ReplayState (Fin n)) (localMachine : Word → Word)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hl : BinaryAllocationSquares.Contract (input G w) localMachine localSquares) :
    finish localMachine (pairBits (input G w,BinaryAllocationDriver.outputCode result)) =
      outputCode result (MaterializedAllocationPayload.squares result.2.table localSquares) := by
  have hi : squaresInput (pairBits (input G w,BinaryAllocationDriver.outputCode result)) =
      BinaryAllocationSquares.input (input G w) result.2.table (GraphResidualConnectivity.capacity G) := by
    simp only [squaresInput,storedContext,storedTable,storedReplay,Function.comp_apply,
      BinaryAllocationDriver.outputCode,BinaryAllocationReplay.stateCode,
      extractPrefix_pairBits,discardPrefix_pairBits,adjacency,input,
      BinaryAllocationSquares.input,BinaryMatrixTransform.pack]
  rw [finish,hi,BinaryAllocationSquares.run_input (input G w) result.2.table
    (GraphResidualConnectivity.capacity G) localMachine localSquares hl]
  simp only [storedValue,storedReplay,Function.comp_apply,BinaryAllocationDriver.outputCode,
    extractPrefix_pairBits,discardPrefix_pairBits,outputCode]

noncomputable def run (select value localMachine : Word → Word) : Word → Word :=
  finish localMachine ∘ attach select value
noncomputable def run_computes {select value localMachine : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) (hl : PolyComputes localMachine) :
    PolyComputes (run select value localMachine) :=
  (attach_computes hs hv).comp (finish_computes hl)

theorem run_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : GraphClassAlgorithm.classTest G = true)
    (select value localMachine : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hs : BinaryAllocationStep.SelectorContract (input G w) select selector)
    (hv : BinaryAllocationStep.ValueContract (input G w) value localValue)
    (hl : BinaryAllocationSquares.Contract (input G w) localMachine localSquares)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hselector : SelectorCorrect (blocks G Finset.univ) localValue selector) :
    ∃ sched : Schedule (blocks G Finset.univ),
      let result := output localValue selector (scheduleList sched) (fun _ => 0) (fun _ => 0)
      run select value localMachine (input G w) =
        outputCode result (MaterializedAllocationPayload.squares result.2.table localSquares) := by
  obtain ⟨sched,hprep⟩ := prepared_input G w
  refine ⟨sched,?_⟩
  simp only [run,Function.comp_apply,attach,driver,hprep]
  rw [BinaryAllocationDriver.run_graph_input G w hG sched (input G w) select value
    selector localValue hs hv hlocal hselector (forward_weight_bits G w (scheduleList sched))]
  exact finish_input G w _ localMachine localSquares hl

theorem output_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (sched : Schedule (blocks G Finset.univ))
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hselector : SelectorCorrect (blocks G Finset.univ) localValue selector)
    (houtput : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (GraphBlockGraphs.blockGraph G S) R ∧
        (∀ u v,R u v^2 = (localSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (localValue B S : ℝ)) :
    let result := output localValue selector (scheduleList sched) (fun _ => 0) (fun _ => 0)
    Feasible (blocks G Finset.univ) (lookup result.2.table) ∧
      phi G (fun e => (w e : ℝ)) = (result.1 : ℝ) ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
        (∀ u v,R u v^2 = (MaterializedAllocationPayload.squares result.2.table localSquares u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (result.1 : ℝ) := by
  let result := output localValue selector (scheduleList sched) (fun _ => 0) (fun _ => 0)
  have hc := MaterializedAllocationDriver.output_correct sched localValue selector hselector
  have hk := MaterializedAllocationTable.output_keys_nodup sched localValue selector (fun _ => 0) (fun _ => 0)
  obtain ⟨R,hR,hQ,hv⟩ := MaterializedAllocationPayload.squares_correct G w result.2.table
    hk.1 hk.2 hc.1 localValue localSquares houtput
  have he := (output_eq_runRecover sched localValue selector (fun _ => 0) (fun _ => 0)).1
  have hr := (runRecover_zero_correct sched localValue selector hselector).2.2.1
  have hv' : result.1 = BlockAllocationDP.run sched localValue (fun _ => 0) (fun _ => 0) :=
    (congrArg Prod.fst he).trans hr
  have hp := GraphAllocationDP.phi_eq_run G (fun e => (w e : ℝ)) sched localValue hlocal
  rw [←hv'] at hp
  rw [hc.2.1] at hv
  exact ⟨hc.1,hp,R,hR,hQ,hv⟩

theorem run_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : GraphClassAlgorithm.classTest G = true)
    (select value localMachine : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hs : BinaryAllocationStep.SelectorContract (input G w) select selector)
    (hv : BinaryAllocationStep.ValueContract (input G w) value localValue)
    (hl : BinaryAllocationSquares.Contract (input G w) localMachine localSquares)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hselector : SelectorCorrect (blocks G Finset.univ) localValue selector)
    (houtput : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (GraphBlockGraphs.blockGraph G S) R ∧
        (∀ u v,R u v^2 = (localSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (localValue B S : ℝ)) :
    ∃ (result : ℚ × ReplayState (Fin n)) (Q : Matrix (Fin n) (Fin n) ℚ),
      run select value localMachine (input G w) = outputCode result Q ∧
      Feasible (blocks G Finset.univ) (lookup result.2.table) ∧
      phi G (fun e => (w e : ℝ)) = (result.1 : ℝ) ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
        (∀ u v,R u v^2 = (Q u v : ℝ)) ∧ objective G (fun e => (w e : ℝ)) R = (result.1 : ℝ) := by
  obtain ⟨sched,he⟩ := run_input G w hG select value localMachine selector localValue
    localSquares hs hv hl hlocal hselector
  exact ⟨_,_,he,output_correct G w sched selector localValue localSquares hlocal hselector houtput⟩

end UnifiedPSD.BinaryGlobalAllocation
