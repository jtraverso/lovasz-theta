import BinaryTriangleState
import BinaryAllocationStep
import BinaryMatrixIncidence

/-! # Actual masked and charged matrix inputs for the graph matching machine -/

namespace UnifiedPSD.BinaryTriangleOracle
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask GraphMatchingMatrices SortedGraphMatching

attribute [local irreducible] BinaryMatrixTransform.run BinaryGraphMask.run
  BinaryGraphMask.erase BinaryFiniteBool.wordEq BinaryFiniteBool.decodeBit
  BinaryRational.encode BinaryRational.decode RationalMatrix.encode RationalMatrix.rowEncode
  WordList.Lookup.run RationalMatrix.getEntry

variable {n : ℕ}

def context (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) : Word :=
  pairBits (RationalMatrix.encode (GraphResidualConnectivity.capacity G),
    RationalMatrix.encode (BookPaddedWeights.edgeWeight G w))

def capacityWord : Word → Word := extractPrefix ∘ extractPrefix
def weightWord : Word → Word := discardPrefix ∘ extractPrefix
def setWord : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def capacityWord_computes : PolyComputes capacityWord :=
  extractPrefix_computes.comp extractPrefix_computes
noncomputable def weightWord_computes : PolyComputes weightWord :=
  extractPrefix_computes.comp discardPrefix_computes
noncomputable def setWord_computes : PolyComputes setWord :=
  discardPrefix_computes.comp discardPrefix_computes

noncomputable def matchingInput (x : Word) : Word :=
  pairBits (BinaryGraphMask.run (pairBits (capacityWord x,setWord x)),weightWord x)
noncomputable def matchingInput_computes : PolyComputes matchingInput :=
  ((capacityWord_computes.pair setWord_computes).comp BinaryGraphMask.run_computes).pair
    weightWord_computes

theorem matchingInput_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (B S : Finset (Fin n)) :
    matchingInput (BinaryAllocationStep.valueInput (context G w) B S) =
      BinaryRationalMatching.input (inputEdges G S) (sortedWeight G w (fun _ => 0)) := by
  simp only [matchingInput,capacityWord,weightWord,setWord,Function.comp_apply,
    BinaryAllocationStep.valueInput,context,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [show BinaryGraphMask.run (pairBits
      (RationalMatrix.encode (GraphResidualConnectivity.capacity G),maskCode S)) =
      RationalMatrix.encode (GraphResidualConnectivity.capacity (GraphBlockGraphs.blockGraph G S))
      from BinaryGraphMask.run_graph G S]
  rw [BinaryRationalMatching.input,maskMatrix_inputEdges,pairMatrix_sortedWeight,chargedMatrix_zero]

def blockWord : Word → Word := extractPrefix ∘ extractPrefix ∘ discardPrefix
def parentWord : Word → Word := discardPrefix ∘ extractPrefix ∘ discardPrefix
def stateWord : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix
def messagesWord : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix
def freeWord : Word → Word := extractPrefix ∘ messagesWord
def busyWord : Word → Word := discardPrefix ∘ messagesWord
noncomputable def blockWord_computes : PolyComputes blockWord :=
  (discardPrefix_computes.comp extractPrefix_computes).comp extractPrefix_computes
noncomputable def parentWord_computes : PolyComputes parentWord :=
  (discardPrefix_computes.comp extractPrefix_computes).comp discardPrefix_computes
noncomputable def stateWord_computes : PolyComputes stateWord :=
  (discardPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def messagesWord_computes : PolyComputes messagesWord :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def freeWord_computes : PolyComputes freeWord := messagesWord_computes.comp extractPrefix_computes
noncomputable def busyWord_computes : PolyComputes busyWord := messagesWord_computes.comp discardPrefix_computes

noncomputable def domainWord (x : Word) : Word :=
  if decodeBit (stateWord x) then blockWord x else
    BinaryGraphMask.erase (pairBits (blockWord x,parentWord x))
noncomputable def domainWord_computes : PolyComputes domainWord :=
  (readBit_computes stateWord_computes).cond blockWord_computes
    ((blockWord_computes.pair parentWord_computes).comp erase_computes)

theorem domainWord_input (ctx : Word) (B : Finset (Fin n)) (p : Fin n) (t : Bool)
    (F0 F1 : Fin n → ℚ) :
    domainWord (BinaryAllocationStep.selectorInput ctx B p t F0 F1) =
      maskCode (MatchingStateReduction.stateDomain B p t) := by
  cases t <;> simp only [domainWord,blockWord,parentWord,stateWord,Function.comp_apply,
    BinaryAllocationStep.selectorInput,extractPrefix_pairBits,discardPrefix_pairBits,
    decodeBit_single,Bool.false_eq_true,ite_true,ite_false,erase_input,
    MatchingStateReduction.stateDomain]

def isParent (x : Word) : Bool := wordEq (pairBits (discardPrefix x,parentWord (extractPrefix x)))
noncomputable def isParent_computes : PolyComputes (fun x => [isParent x]) :=
  (discardPrefix_computes.pair (extractPrefix_computes.comp parentWord_computes)).comp wordEq_computes
noncomputable def freeEntry (x : Word) : Word :=
  Lookup.run (pairBits (discardPrefix x,freeWord (extractPrefix x)))
noncomputable def busyEntry (x : Word) : Word :=
  Lookup.run (pairBits (discardPrefix x,busyWord (extractPrefix x)))
noncomputable def freeEntry_computes : PolyComputes freeEntry :=
  (discardPrefix_computes.pair (extractPrefix_computes.comp freeWord_computes)).comp Lookup.run_computes
noncomputable def busyEntry_computes : PolyComputes busyEntry :=
  (discardPrefix_computes.pair (extractPrefix_computes.comp busyWord_computes)).comp Lookup.run_computes
noncomputable def charge (x : Word) : Word := if isParent x then BinaryRational.encode 0 else
  BinaryRational.encode (BinaryRational.decode (busyEntry x)-BinaryRational.decode (freeEntry x))
noncomputable def charge_computes : PolyComputes charge :=
  isParent_computes.cond (RatOps.const 0)
    (RatOps.sub (RatOps.ofWords busyEntry_computes) (RatOps.ofWords freeEntry_computes))

theorem charge_input (ctx : Word) (B : Finset (Fin n)) (p v : Fin n) (t : Bool)
    (F0 F1 : Fin n → ℚ) :
    charge (pairBits (BinaryAllocationStep.selectorInput ctx B p t F0 F1,v.val.bits)) =
      BinaryRational.encode (TriangleFreeFastMessages.parentCharge F0 F1 p v) := by
  simp only [charge,isParent,freeEntry,busyEntry,freeWord,busyWord,messagesWord,parentWord,
    BinaryAllocationStep.selectorInput,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,wordEq_pair,bits_eq_iff,RationalMatrix.rowEncode_eq,lookup_ofFn,
    BinaryRational.decode_encode,decide_eq_true_eq,TriangleFreeFastMessages.parentCharge]
  split_ifs <;> rfl

attribute [local irreducible] charge

noncomputable def rowCharge (x : Word) : Word :=
  charge (pairBits (BinaryMatrixTransform.context x,BinaryMatrixTransform.row x))
noncomputable def colCharge (x : Word) : Word :=
  charge (pairBits (BinaryMatrixTransform.context x,BinaryMatrixTransform.col x))
noncomputable def rowCharge_computes : PolyComputes rowCharge :=
  (BinaryMatrixTransform.context_computes.pair BinaryMatrixTransform.row_computes).comp charge_computes
noncomputable def colCharge_computes : PolyComputes colCharge :=
  (BinaryMatrixTransform.context_computes.pair BinaryMatrixTransform.col_computes).comp charge_computes
noncomputable def adjacency (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (capacityWord (BinaryMatrixTransform.context x),
    BinaryMatrixTransform.row x),BinaryMatrixTransform.col x))
noncomputable def adjacency_computes : PolyComputes adjacency :=
  (((BinaryMatrixTransform.context_computes.comp capacityWord_computes).pair
    BinaryMatrixTransform.row_computes).pair BinaryMatrixTransform.col_computes).comp
      RationalMatrix.getEntry_computes
noncomputable def chargedEntry (x : Word) : Word := BinaryRational.encode
  ((BinaryRational.decode (BinaryMatrixTransform.entry x)+BinaryRational.decode (rowCharge x)+
    BinaryRational.decode (colCharge x))*BinaryRational.decode (adjacency x))
noncomputable def chargedEntry_computes : PolyComputes chargedEntry :=
  RatOps.mul (RatOps.add (RatOps.add (RatOps.ofWords BinaryMatrixTransform.entry_computes)
    (RatOps.ofWords rowCharge_computes)) (RatOps.ofWords colCharge_computes))
    (RatOps.ofWords adjacency_computes)

noncomputable def chargedWord (x : Word) : Word :=
  BinaryMatrixTransform.run chargedEntry (pairBits (x,weightWord x))
noncomputable def chargedWord_computes : PolyComputes chargedWord :=
  (id_computes.pair weightWord_computes).comp (BinaryMatrixTransform.run_computes chargedEntry_computes)

theorem transformRow_callback (ctx : Word) (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    BinaryMatrixTransform.row (BinaryMatrixTransform.callback ctx A i j) = i.val.bits := by
  simp only [BinaryMatrixTransform.row,BinaryMatrixTransform.callback,
    extractPrefix_pairBits,discardPrefix_pairBits]

theorem transformCol_callback (ctx : Word) (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    BinaryMatrixTransform.col (BinaryMatrixTransform.callback ctx A i j) = j.val.bits := by
  simp only [BinaryMatrixTransform.col,BinaryMatrixTransform.callback,discardPrefix_pairBits]

theorem chargedWord_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (B : Finset (Fin n)) (p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    chargedWord (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      RationalMatrix.encode (chargedMatrix G w (TriangleFreeFastMessages.parentCharge F0 F1 p)) := by
  unfold chargedWord
  have hw : weightWord (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      RationalMatrix.encode (BookPaddedWeights.edgeWeight G w) := by
    simp only [weightWord,Function.comp_apply,BinaryAllocationStep.selectorInput,context,
      extractPrefix_pairBits,discardPrefix_pairBits]
  rw [hw]
  apply BinaryMatrixTransform.run_pack
  intro i j
  rw [chargedEntry,BinaryMatrixTransform.entry_callback]
  have hr : rowCharge (BinaryMatrixTransform.callback
      (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1)
      (BookPaddedWeights.edgeWeight G w) i j) =
      BinaryRational.encode (TriangleFreeFastMessages.parentCharge F0 F1 p i) := by
    simp only [rowCharge,BinaryMatrixTransform.context_callback,transformRow_callback,charge_input]
  have hc : colCharge (BinaryMatrixTransform.callback
      (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1)
      (BookPaddedWeights.edgeWeight G w) i j) =
      BinaryRational.encode (TriangleFreeFastMessages.parentCharge F0 F1 p j) := by
    simp only [colCharge,BinaryMatrixTransform.context_callback,transformCol_callback,charge_input]
  have ha : adjacency (BinaryMatrixTransform.callback
      (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1)
      (BookPaddedWeights.edgeWeight G w) i j) =
      BinaryRational.encode (GraphResidualConnectivity.capacity G i j) := by
    simp only [adjacency,BinaryMatrixTransform.context_callback,transformRow_callback,
      transformCol_callback,capacityWord,Function.comp_apply,
      BinaryAllocationStep.selectorInput,context,extractPrefix_pairBits]
    exact RationalMatrix.getEntry_encode _ i j
  rw [hr,hc,ha]
  simp only [BinaryRational.decode_encode]
  apply congrArg BinaryRational.encode
  by_cases h : G.Adj i j <;> simp only [chargedMatrix,BookPaddedWeights.edgeWeight,
    GraphResidualConnectivity.capacity,h,dite_true,dite_false,ite_true,ite_false,mul_one,mul_zero]

noncomputable def chargedInput (x : Word) : Word :=
  pairBits (BinaryGraphMask.run (pairBits (capacityWord x,domainWord x)),chargedWord x)
noncomputable def chargedInput_computes : PolyComputes chargedInput :=
  ((capacityWord_computes.pair domainWord_computes).comp BinaryGraphMask.run_computes).pair
    chargedWord_computes

theorem chargedInput_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (B : Finset (Fin n)) (p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    chargedInput (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      BinaryRationalMatching.input (inputEdges G (MatchingStateReduction.stateDomain B p t))
        (sortedWeight G w (TriangleFreeFastMessages.parentCharge F0 F1 p)) := by
  rw [chargedInput,domainWord_input,chargedWord_input]
  simp only [capacityWord,Function.comp_apply,BinaryAllocationStep.selectorInput,context,
    extractPrefix_pairBits]
  rw [show BinaryGraphMask.run (pairBits
      (RationalMatrix.encode (GraphResidualConnectivity.capacity G),
        maskCode (MatchingStateReduction.stateDomain B p t))) =
      RationalMatrix.encode (GraphResidualConnectivity.capacity
        (GraphBlockGraphs.blockGraph G (MatchingStateReduction.stateDomain B p t)))
      from BinaryGraphMask.run_graph G _]
  rw [BinaryRationalMatching.input,maskMatrix_inputEdges,pairMatrix_sortedWeight]

end UnifiedPSD.BinaryTriangleOracle
