import BinaryBookHubs
import BinaryBookSelection
import BinaryBookOutput
import BinaryAllocationSquares
import BinaryPayloadDecode

/-! # Binary dispatch between concrete book and matching subprograms

The graph supplies the book hubs through a verified finite scan. The
fallback programs are composed with this dispatch at the closed endpoint.
-/

namespace UnifiedPSD.BinaryLocalDispatch
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] BinaryBookHubs.run BinaryBookValue.selected BinaryBookMatrix.run
  BinaryBookSelection.run

def context {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) : Word :=
  pairBits (RationalMatrix.encode (GraphResidualConnectivity.capacity G),
    RationalMatrix.encode (BookPaddedWeights.edgeWeight G w))

def contextWord : Word → Word := extractPrefix
def graphWord : Word → Word := extractPrefix ∘ contextWord
def weightWord : Word → Word := discardPrefix ∘ contextWord
def blockWord : Word → Word := extractPrefix ∘ discardPrefix
def selectedWord : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def contextWord_computes : PolyComputes contextWord := extractPrefix_computes
noncomputable def graphWord_computes : PolyComputes graphWord := contextWord_computes.comp extractPrefix_computes
noncomputable def weightWord_computes : PolyComputes weightWord := contextWord_computes.comp discardPrefix_computes
noncomputable def blockWord_computes : PolyComputes blockWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def selectedWord_computes : PolyComputes selectedWord := discardPrefix_computes.comp discardPrefix_computes

noncomputable def found (x : Word) : Word := BinaryBookHubs.run (pairBits (graphWord x,blockWord x))
noncomputable def found_computes : PolyComputes found :=
  (graphWord_computes.pair blockWord_computes).comp BinaryBookHubs.run_computes

theorem found_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (B S : Finset (Fin n)) :
    found (BinaryAllocationStep.valueInput (context G w) B S) =
      Find.optionEncode ((BinaryBookHubs.chosen G B).map BinaryBookHubs.pairCode) := by
  simp only [found,graphWord,contextWord,blockWord,BinaryAllocationStep.valueInput,context,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]
  exact BinaryBookHubs.run_input G B

noncomputable def bookInput (x : Word) : Word :=
  pairBits (pairBits (weightWord x,selectedWord x),(found x).tail)
noncomputable def bookInput_computes : PolyComputes bookInput :=
  (weightWord_computes.pair selectedWord_computes).pair (found_computes.comp WordOperations.tail_computes)

theorem bookInput_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)
    (B S : Finset (Fin n)) (a b : Fin n) (h : BinaryBookHubs.chosen G B = some (a,b)) :
    bookInput (BinaryAllocationStep.valueInput (context G w) B S) =
      BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b := by
  rw [bookInput,found_input,h]
  simp only [weightWord,contextWord,selectedWord,BinaryAllocationStep.valueInput,context,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,Option.map_some,
    Find.optionEncode,List.tail_cons,BinaryBookHubs.pairCode,BinaryBookGraphInput.input,
    BinaryGraphQuery.input,BinaryGraphMask.input]

noncomputable def value (fallback : Word → Word) (x : Word) : Word :=
  if found x = [] then fallback x else BinaryBookValue.selected (bookInput x)
noncomputable def value_computes {fallback : Word → Word} (hf : PolyComputes fallback) :
    PolyComputes (value fallback) := by
  have h := (found_computes.comp isEmpty_computes).cond hf
    (bookInput_computes.comp BinaryBookValue.selected_computes)
  change PolyComputes (fun x => if found x = [] then fallback x else BinaryBookValue.selected (bookInput x))
  simpa only [Function.comp_apply,decide_eq_true_eq] using h

noncomputable def squares (fallback : Word → Word) (x : Word) : Word :=
  if found x = [] then fallback x else BinaryBookMatrix.run (bookInput x)
noncomputable def squares_computes {fallback : Word → Word} (hf : PolyComputes fallback) :
    PolyComputes (squares fallback) := by
  have h := (found_computes.comp isEmpty_computes).cond hf
    (bookInput_computes.comp BinaryBookMatrix.run_computes)
  change PolyComputes (fun x => if found x = [] then fallback x else BinaryBookMatrix.run (bookInput x))
  simpa only [Function.comp_apply,decide_eq_true_eq] using h

def selectorStep : Word → Word := extractPrefix ∘ discardPrefix
def selectorParent : Word → Word := discardPrefix ∘ selectorStep
def selectorBlock : Word → Word := extractPrefix ∘ selectorStep
def selectorData : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def selectorStep_computes : PolyComputes selectorStep := discardPrefix_computes.comp extractPrefix_computes
noncomputable def selectorParent_computes : PolyComputes selectorParent := selectorStep_computes.comp discardPrefix_computes
noncomputable def selectorBlock_computes : PolyComputes selectorBlock := selectorStep_computes.comp extractPrefix_computes
noncomputable def selectorData_computes : PolyComputes selectorData := discardPrefix_computes.comp discardPrefix_computes

def selectorQuery (x : Word) : Word := pairBits (contextWord x,pairBits (selectorBlock x,selectorBlock x))
noncomputable def selectorQuery_computes : PolyComputes selectorQuery :=
  contextWord_computes.pair (selectorBlock_computes.pair selectorBlock_computes)

theorem selectorQuery_input {n : ℕ} (ctx : Word) (B : Finset (Fin n)) (p : Fin n) (t : Bool)
    (F0 F1 : Fin n → ℚ) :
    selectorQuery (BinaryAllocationStep.selectorInput ctx B p t F0 F1) =
      BinaryAllocationStep.valueInput ctx B B := by
  simp only [selectorQuery,contextWord,selectorBlock,selectorStep,BinaryAllocationStep.selectorInput,
    BinaryAllocationStep.valueInput,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]

noncomputable def selectorFound : Word → Word := found ∘ selectorQuery
noncomputable def selectorFound_computes : PolyComputes selectorFound := selectorQuery_computes.comp found_computes
noncomputable def bookSelectorInput (x : Word) : Word :=
  pairBits (bookInput (selectorQuery x),pairBits (selectorParent x,selectorData x))
noncomputable def bookSelectorInput_computes : PolyComputes bookSelectorInput :=
  (selectorQuery_computes.comp bookInput_computes).pair (selectorParent_computes.pair selectorData_computes)

theorem bookSelectorInput_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ)
    (h : BinaryBookHubs.chosen G B = some (a,b)) :
    bookSelectorInput (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      BinaryBookScores.input (BookPaddedWeights.edgeWeight G w) B a b p t F0 F1 := by
  rw [bookSelectorInput,selectorQuery_input,bookInput_input G w B B a b h]
  simp only [selectorParent,selectorStep,selectorData,BinaryAllocationStep.selectorInput,
    BinaryBookScores.input,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]

noncomputable def select (fallback : Word → Word) (x : Word) : Word :=
  if selectorFound x = [] then fallback x else BinaryBookSelection.run (bookSelectorInput x)
noncomputable def select_computes {fallback : Word → Word} (hf : PolyComputes fallback) :
    PolyComputes (select fallback) := by
  have h := (selectorFound_computes.comp isEmpty_computes).cond hf
    (bookSelectorInput_computes.comp BinaryBookSelection.run_computes)
  change PolyComputes (fun x => if selectorFound x = [] then fallback x else BinaryBookSelection.run (bookSelectorInput x))
  simpa only [Function.comp_apply,decide_eq_true_eq] using h

end UnifiedPSD.BinaryLocalDispatch
