import BinaryBookValue
import BinaryBookCandidates

/-! # Exact binary scores for the selected-book state candidates -/

namespace UnifiedPSD.BinaryBookScores
open scoped BigOperators
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith WordList.Lookup.run WordList.Indices.run
  BinaryBookValue.selected

def input {n : ℕ} (W : Fin n → Fin n → ℚ) (B : Finset (Fin n)) (a b p : Fin n)
    (t : Bool) (F0 F1 : Fin n → ℚ) : Word :=
  pairBits (BinaryBookGraphInput.input W B a b,pairBits (p.val.bits,
    pairBits ([t],pairBits (RationalMatrix.rowEncode F0,RationalMatrix.rowEncode F1))))

def book : Word → Word := extractPrefix
def rest : Word → Word := discardPrefix
def parent : Word → Word := extractPrefix ∘ rest
def state : Word → Word := extractPrefix ∘ discardPrefix ∘ rest
def rows : Word → Word := discardPrefix ∘ discardPrefix ∘ rest
def freeRow : Word → Word := extractPrefix ∘ rows
def busyRow : Word → Word := discardPrefix ∘ rows
def block : Word → Word := BinaryBookGraphInput.maskWord ∘ book
def matrix : Word → Word := BinaryGraphQuery.matrixWord ∘ book
def firstHub : Word → Word := BinaryGraphQuery.firstWord ∘ book
def secondHub : Word → Word := BinaryGraphQuery.secondWord ∘ book
noncomputable def book_computes : PolyComputes book := extractPrefix_computes
noncomputable def rest_computes : PolyComputes rest := discardPrefix_computes
noncomputable def parent_computes : PolyComputes parent := rest_computes.comp extractPrefix_computes
noncomputable def state_computes : PolyComputes state :=
  (rest_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def rows_computes : PolyComputes rows :=
  (rest_computes.comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def freeRow_computes : PolyComputes freeRow := rows_computes.comp extractPrefix_computes
noncomputable def busyRow_computes : PolyComputes busyRow := rows_computes.comp discardPrefix_computes
noncomputable def block_computes : PolyComputes block := book_computes.comp BinaryBookGraphInput.maskWord_computes
noncomputable def matrix_computes : PolyComputes matrix := book_computes.comp BinaryGraphQuery.matrixWord_computes
noncomputable def firstHub_computes : PolyComputes firstHub := book_computes.comp BinaryGraphQuery.firstWord_computes
noncomputable def secondHub_computes : PolyComputes secondHub := book_computes.comp BinaryGraphQuery.secondWord_computes

def candidateInput (x : Word) : Word := pairBits (block x,
  pairBits (pairBits (firstHub x,secondHub x),pairBits (parent x,state x)))
noncomputable def candidateInput_computes : PolyComputes candidateInput :=
  block_computes.pair ((firstHub_computes.pair secondHub_computes).pair
    (parent_computes.pair state_computes))

theorem candidateInput_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    candidateInput (input W B a b p t F0 F1) = BinaryBookCandidates.input B a b p t := by
  simp only [candidateInput,block,firstHub,secondHub,parent,state,book,rest,input,
    BinaryBookGraphInput.input,BinaryBookGraphInput.maskWord,BinaryGraphQuery.input,
    BinaryGraphMask.input,BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,
    BinaryBookCandidates.input,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]

def localValue {n : ℕ} (W : Fin n → Fin n → ℚ) (a b : Fin n) (S : Finset (Fin n)) : ℚ :=
  (BookDirect.output (BinaryBookGraphInput.leafWeight false W S a b)
    (BinaryBookGraphInput.leafWeight true W S a b) (if a ∈ S ∧ b ∈ S then W a b else 0)).value

def valueInput (x : Word) : Word := pairBits (pairBits (matrix (extractPrefix x),discardPrefix x),
  pairBits (firstHub (extractPrefix x),secondHub (extractPrefix x)))
noncomputable def valueInput_computes : PolyComputes valueInput :=
  (((extractPrefix_computes.comp matrix_computes).pair discardPrefix_computes).pair
    ((extractPrefix_computes.comp firstHub_computes).pair
      (extractPrefix_computes.comp secondHub_computes)))

theorem valueInput_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    valueInput (pairBits (input W B a b p t F0 F1,maskCode S)) =
      BinaryBookGraphInput.input W S a b := by
  simp only [valueInput,matrix,firstHub,secondHub,book,input,BinaryBookGraphInput.input,
    BinaryGraphQuery.input,BinaryGraphMask.input,BinaryGraphQuery.matrixWord,
    BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits]

noncomputable def value : Word → Word := BinaryBookValue.selected ∘ valueInput
noncomputable def value_computes : PolyComputes value := valueInput_computes.comp BinaryBookValue.selected_computes

theorem value_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    value (pairBits (input W B a b p t F0 F1,maskCode S)) = BinaryRational.encode (localValue W a b S) := by
  rw [value,Function.comp_apply,valueInput_input,BinaryBookValue.selected,Function.comp_apply,
    BinaryBookGraphInput.run_input,BinaryBookValue.run_input]
  rfl

theorem localValue_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B S : Finset (Fin n)} {a b : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (hSB : S ⊆ B) :
    localValue (BookPaddedWeights.edgeWeight G w) a b S = BookPaddedOptimizer.value G w hbook S hSB := by
  have h := BinaryBookValue.selected_input G w hbook hSB
  rw [BinaryBookValue.selected,Function.comp_apply,BinaryBookGraphInput.run_input,
    BinaryBookValue.run_input] at h
  have hd := congrArg BinaryRational.decode h
  simpa only [BinaryRational.decode_encode,localValue] using hd

def pointContext : Word → Word := extractPrefix ∘ extractPrefix
def selectedMask : Word → Word := discardPrefix ∘ extractPrefix
def vertex : Word → Word := discardPrefix
noncomputable def pointContext_computes : PolyComputes pointContext := extractPrefix_computes.comp extractPrefix_computes
noncomputable def selectedMask_computes : PolyComputes selectedMask := extractPrefix_computes.comp discardPrefix_computes
noncomputable def vertex_computes : PolyComputes vertex := discardPrefix_computes
noncomputable def selectedMember (x : Word) : Bool := member (pairBits (selectedMask x,vertex x))
noncomputable def selectedMember_computes : PolyComputes (fun x => [selectedMember x]) :=
  (selectedMask_computes.pair vertex_computes).comp member_computes
noncomputable def blockMember (x : Word) : Bool := member (pairBits (block (pointContext x),vertex x))
noncomputable def blockMember_computes : PolyComputes (fun x => [blockMember x]) :=
  ((pointContext_computes.comp block_computes).pair vertex_computes).comp member_computes
def sameParent (x : Word) : Bool := wordEq (pairBits (vertex x,parent (pointContext x)))
noncomputable def sameParent_computes : PolyComputes (fun x => [sameParent x]) :=
  (vertex_computes.pair (pointContext_computes.comp parent_computes)).comp wordEq_computes
noncomputable def eligible (x : Word) : Bool := selectedMember x && blockMember x && !sameParent x
noncomputable def eligible_computes : PolyComputes (fun x => [eligible x]) :=
  and_computes (and_computes selectedMember_computes blockMember_computes)
    (not_computes sameParent_computes)

theorem eligible_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p v : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    eligible (pairBits (pairBits (input W B a b p t F0 F1,maskCode S),v.val.bits)) =
      decide (v ∈ S ∩ B.erase p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligible,selectedMember,blockMember,sameParent,pointContext,selectedMask,vertex,
    block,parent,book,rest,input,BinaryBookGraphInput.input,BinaryBookGraphInput.maskWord,
    BinaryGraphQuery.input,BinaryGraphMask.input,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,wordEq_pair,bits_eq_iff,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
    Finset.mem_inter,Finset.mem_erase]
  tauto

noncomputable def rowEntry (busy : Bool) (x : Word) : Word :=
  Lookup.run (pairBits (vertex x,if busy then busyRow (pointContext x) else freeRow (pointContext x)))
noncomputable def rowEntry_computes (busy : Bool) : PolyComputes (rowEntry busy) := by
  cases busy
  · exact (vertex_computes.pair (pointContext_computes.comp freeRow_computes)).comp Lookup.run_computes
  · exact (vertex_computes.pair (pointContext_computes.comp busyRow_computes)).comp Lookup.run_computes

theorem rowEntry_input {n : ℕ} (busy : Bool) (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p v : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    rowEntry busy (pairBits (pairBits (input W B a b p t F0 F1,maskCode S),v.val.bits)) =
      BinaryRational.encode (if busy then F1 v else F0 v) := by
  cases busy <;> simp only [rowEntry,vertex,pointContext,busyRow,freeRow,rows,rest,input,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,Bool.false_eq_true,ite_true,ite_false,
    RationalMatrix.rowEncode_eq,lookup_ofFn]

noncomputable def charge (x : Word) : Word := if eligible x then
  BinaryRational.encode (BinaryRational.decode (rowEntry true x)-BinaryRational.decode (rowEntry false x))
  else BinaryRational.encode 0
noncomputable def charge_computes : PolyComputes charge := eligible_computes.cond
  (RatOps.sub (RatOps.ofWords (rowEntry_computes true)) (RatOps.ofWords (rowEntry_computes false)))
  (RatOps.const 0)

theorem charge_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p v : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    charge (pairBits (pairBits (input W B a b p t F0 F1,maskCode S),v.val.bits)) =
      BinaryRational.encode (if v ∈ S ∩ B.erase p then F1 v-F0 v else 0) := by
  simp only [charge,eligible_input,decide_eq_true_eq,rowEntry_input,Bool.false_eq_true,ite_true,ite_false,
    BinaryRational.decode_encode]
  split_ifs <;> rfl

noncomputable def charges (x : Word) : Word := mapWith charge
  (pairBits (x,Indices.run (discardPrefix x)))
noncomputable def charges_computes : PolyComputes charges :=
  (id_computes.pair (discardPrefix_computes.comp Indices.run_computes)).comp (mapWith_computes charge_computes)

theorem charges_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    charges (pairBits (input W B a b p t F0 F1,maskCode S)) = RationalArray.encode
      (List.ofFn (fun v : Fin n => if v ∈ S ∩ B.erase p then F1 v-F0 v else 0)) := by
  simp only [charges,discardPrefix_pairBits,maskCode,indices_ofFn,mapWith_ofFn]
  change encode (List.ofFn (fun v : Fin n => charge
    (pairBits (pairBits (input W B a b p t F0 F1,maskCode S),v.val.bits)))) = _
  simp only [charge_input,RationalArray.encode,List.map_ofFn,Function.comp_def]

noncomputable def score (x : Word) : Word := BinaryRational.encode
  (BinaryRational.decode (value x)+BinaryRational.decode (RationalArray.sumWords (charges x)))
noncomputable def score_computes : PolyComputes score :=
  RatOps.add (RatOps.ofWords value_computes)
    (RatOps.ofWords (charges_computes.comp RationalArray.sumWords_computes))

theorem score_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B S : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    score (pairBits (input W B a b p t F0 F1,maskCode S)) = BinaryRational.encode
      (AllocationMessages.chargedLocal B p (localValue W a b) F0 F1 S) := by
  rw [score,value_input,charges_input,RationalArray.sumWords_encode]
  simp only [BinaryRational.decode_encode,List.sum_ofFn,AllocationMessages.chargedLocal,
    AllocationMessages.delta]
  congr 2
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

end UnifiedPSD.BinaryBookScores
