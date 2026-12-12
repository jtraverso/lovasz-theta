import BinaryGraphQuery
import BinaryBookPair
import BookPaddedWeights

/-! # Polynomial input encoding for each selected book block

The supplied context is a rational weight matrix, a selected-vertex mask,
and two hub indices. Every coefficient is computed by membership tests and
matrix lookups; the extension-of-weights identity is a theorem only.
-/

namespace UnifiedPSD.BinaryBookGraphInput

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith WordList.Lookup.run WordList.Indices.run
  RationalMatrix.getEntry

def input {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (a b : Fin n) : Word :=
  BinaryGraphQuery.input W S a b

theorem getEntry_function {n : ℕ} (W : Fin n → Fin n → ℚ) (a b : Fin n) :
    RationalMatrix.getEntry (pairBits (pairBits (RationalMatrix.encode W,a.val.bits),b.val.bits)) =
      BinaryRational.encode (W a b) := RationalMatrix.getEntry_encode W a b

def maskWord : Word → Word := discardPrefix ∘ extractPrefix
noncomputable def maskWord_computes : PolyComputes maskWord :=
  extractPrefix_computes.comp discardPrefix_computes

def hub (second : Bool) : Word → Word :=
  if second then BinaryGraphQuery.secondWord else BinaryGraphQuery.firstWord
noncomputable def hub_computes (second : Bool) : PolyComputes (hub second) := by
  cases second
  · exact BinaryGraphQuery.firstWord_computes
  · exact BinaryGraphQuery.secondWord_computes

def outerHub (second : Bool) : Word → Word := hub second ∘ extractPrefix
noncomputable def outerHub_computes (second : Bool) : PolyComputes (outerHub second) :=
  extractPrefix_computes.comp (hub_computes second)
def outerMask : Word → Word := maskWord ∘ extractPrefix
noncomputable def outerMask_computes : PolyComputes outerMask :=
  extractPrefix_computes.comp maskWord_computes

noncomputable def selectedHub (second : Bool) (x : Word) : Bool :=
  member (pairBits (outerMask x,outerHub second x))
noncomputable def selectedHub_computes (second : Bool) :
    PolyComputes (fun x => [selectedHub second x]) :=
  (outerMask_computes.pair (outerHub_computes second)).comp member_computes
noncomputable def selectedLeaf (x : Word) : Bool := member (pairBits (outerMask x,discardPrefix x))
noncomputable def selectedLeaf_computes : PolyComputes (fun x => [selectedLeaf x]) :=
  (outerMask_computes.pair discardPrefix_computes).comp member_computes
def sameHub (second : Bool) (x : Word) : Bool := wordEq (pairBits (discardPrefix x,outerHub second x))
noncomputable def sameHub_computes (second : Bool) : PolyComputes (fun x => [sameHub second x]) :=
  (discardPrefix_computes.pair (outerHub_computes second)).comp wordEq_computes

noncomputable def keep (second : Bool) (x : Word) : Bool :=
  selectedHub second x && selectedLeaf x && !sameHub false x && !sameHub true x
noncomputable def keep_computes (second : Bool) : PolyComputes (fun x => [keep second x]) :=
  and_computes (and_computes (and_computes (selectedHub_computes second) selectedLeaf_computes)
    (not_computes (sameHub_computes false))) (not_computes (sameHub_computes true))

noncomputable def weight (second : Bool) (x : Word) : Word :=
  RationalMatrix.getEntry (pairBits
    (pairBits (BinaryGraphQuery.matrixWord (extractPrefix x),outerHub second x),discardPrefix x))
noncomputable def weight_computes (second : Bool) : PolyComputes (weight second) :=
  (((extractPrefix_computes.comp BinaryGraphQuery.matrixWord_computes).pair
    (outerHub_computes second)).pair discardPrefix_computes).comp RationalMatrix.getEntry_computes

noncomputable def coefficient (second : Bool) (x : Word) : Word :=
  if keep second x then weight second x else BinaryRational.encode 0
noncomputable def coefficient_computes (second : Bool) : PolyComputes (coefficient second) :=
  (keep_computes second).cond (weight_computes second) (const_computes (BinaryRational.encode 0))

def leafWeight {n : ℕ} (second : Bool) (W : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (a b i : Fin n) : ℚ :=
  if (if second then b else a) ∈ S ∧ i ∈ S ∧ i ≠ a ∧ i ≠ b then
    W (if second then b else a) i else 0

theorem coefficient_input {n : ℕ} (second : Bool) (W : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (a b i : Fin n) :
    coefficient second (pairBits (input W S a b,i.val.bits)) =
      BinaryRational.encode (leafWeight second W S a b i) := by
  cases second <;>
    simp only [coefficient,keep,selectedHub,selectedLeaf,sameHub,weight,outerMask,
      outerHub,hub,maskWord,input,BinaryGraphQuery.input,BinaryGraphMask.input,
      BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,BinaryGraphQuery.matrixWord,
      Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,ite_true,ite_false,
      member_maskCode,wordEq_pair,bits_eq_iff,← decide_not,getEntry_function,
      leafWeight,Bool.false_eq_true,← Bool.decide_and,decide_eq_true_eq,apply_ite,and_assoc]
  all_goals split_ifs <;> rfl

noncomputable def vector (second : Bool) (x : Word) : Word :=
  mapWith (coefficient second) (pairBits (x,Indices.run (BinaryGraphQuery.matrixWord x)))
noncomputable def vector_computes (second : Bool) : PolyComputes (vector second) :=
  (id_computes.pair (BinaryGraphQuery.matrixWord_computes.comp Indices.run_computes)).comp
    (mapWith_computes (coefficient_computes second))

theorem matrix_input {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (a b : Fin n) :
    BinaryGraphQuery.matrixWord (input W S a b) = RationalMatrix.encode W := by
  simp only [BinaryGraphQuery.matrixWord,input,BinaryGraphQuery.input,BinaryGraphMask.input,
    Function.comp_apply,extractPrefix_pairBits]

theorem vector_input {n : ℕ} (second : Bool) (W : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (a b : Fin n) :
    vector second (input W S a b) = RationalMatrix.rowEncode (leafWeight second W S a b) := by
  rw [vector,matrix_input]
  simp only [RationalMatrix.encode,indices_ofFn,mapWith_ofFn,coefficient_input,
    RationalMatrix.rowEncode_eq]

noncomputable def keepHub (second : Bool) (x : Word) : Bool :=
  member (pairBits (maskWord x,hub second x))
noncomputable def keepHub_computes (second : Bool) : PolyComputes (fun x => [keepHub second x]) :=
  (maskWord_computes.pair (hub_computes second)).comp member_computes
noncomputable def coupling (x : Word) : Word :=
  if keepHub false x && keepHub true x then BinaryGraphQuery.entryWord x else BinaryRational.encode 0
noncomputable def coupling_computes : PolyComputes coupling :=
  (and_computes (keepHub_computes false) (keepHub_computes true)).cond
    BinaryGraphQuery.entryWord_computes (const_computes (BinaryRational.encode 0))

theorem coupling_input {n : ℕ} (W : Fin n → Fin n → ℚ)
    (S : Finset (Fin n)) (a b : Fin n) :
    coupling (input W S a b) = BinaryRational.encode (if a ∈ S ∧ b ∈ S then W a b else 0) := by
  simp only [coupling,keepHub,hub,maskWord,input,BinaryGraphQuery.input,BinaryGraphMask.input,
    BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,BinaryGraphQuery.matrixWord,
    BinaryGraphQuery.entryWord,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    Bool.false_eq_true,ite_true,ite_false,member_maskCode,← Bool.decide_and,decide_eq_true_eq,
    getEntry_function,apply_ite]
  split_ifs <;> rfl

noncomputable def run (x : Word) : Word := pairBits (vector false x,pairBits (vector true x,coupling x))
noncomputable def run_computes : PolyComputes run :=
  (vector_computes false).pair ((vector_computes true).pair coupling_computes)

theorem run_input {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (a b : Fin n) :
    run (input W S a b) = BinaryBookPair.input
      (leafWeight false W S a b) (leafWeight true W S a b) (if a ∈ S ∧ b ∈ S then W a b else 0) := by
  rw [run,vector_input,vector_input,coupling_input]
  rfl

theorem run_pushed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B S : Finset (Fin n)} {a b : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (hSB : S ⊆ B) :
    run (input (BookPaddedWeights.edgeWeight G w) S a b) =
      BinaryBookPair.input
        (fun i => BookPaddedOptimizer.pushedWeight G w hbook S hSB (BookEdges.edgeLabel (some (.inl i))))
        (fun i => BookPaddedOptimizer.pushedWeight G w hbook S hSB (BookEdges.edgeLabel (some (.inr i))))
        (BookPaddedOptimizer.pushedWeight G w hbook S hSB (BookEdges.edgeLabel none)) := by
  rw [run_input]
  simp only [BookPaddedWeights.first_weight,BookPaddedWeights.second_weight,
    BookPaddedWeights.hub_weight]
  rfl

end UnifiedPSD.BinaryBookGraphInput
