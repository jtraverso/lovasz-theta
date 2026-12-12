import BinaryOptionalValue
import BinaryMatchingMask
import ListMatchingRecovery

/-! # One exact binary matching-recovery step

The immutable context is the signed weight matrix. The accumulator contains
the remaining edge mask and the selected edge mask. Two calls to the exact
value machine decide whether the current edge must be selected.
-/

namespace UnifiedPSD.BinaryOptionalRecoveryStep
open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryFiniteBool BinaryOptionalEncoding OptionalMatchingAlgorithm

abbrev Word := List Bool
variable {n : ℕ}
local instance : LinearOrder (Pair n) := edgeOrder n
local instance : DecidableEq (Pair n) := (edgeOrder n).toDecidableEq

attribute [local irreducible] BinaryOptionalValue.run BinaryOptionalValue.active
  BinaryMatchingMask.erase BinaryMatchingMask.insert BinaryMatchingMask.remainder

def stateCode (s : Finset (Pair n) × Finset (Pair n)) : Word :=
  pairBits (RationalMatrix.encode (maskMatrix s.1),RationalMatrix.encode (maskMatrix s.2))
def input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) : Word :=
  pairBits (RationalMatrix.encode (weightMatrix w),pairBits (BinaryPairCoordinates.code e,stateCode s))

def weightsWord : Word → Word := extractPrefix
def edgeWord : Word → Word := extractPrefix ∘ discardPrefix
def stateWord : Word → Word := discardPrefix ∘ discardPrefix
def activeWord : Word → Word := extractPrefix ∘ stateWord
def selectedWord : Word → Word := discardPrefix ∘ stateWord
noncomputable def weightsWord_computes : PolyComputes weightsWord := extractPrefix_computes
noncomputable def edgeWord_computes : PolyComputes edgeWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def stateWord_computes : PolyComputes stateWord := discardPrefix_computes.comp discardPrefix_computes
noncomputable def activeWord_computes : PolyComputes activeWord := stateWord_computes.comp extractPrefix_computes
noncomputable def selectedWord_computes : PolyComputes selectedWord := stateWord_computes.comp discardPrefix_computes

def queryWord (x : Word) : Word := pairBits (activeWord x,weightsWord x)
noncomputable def queryWord_computes : PolyComputes queryWord := activeWord_computes.pair weightsWord_computes
noncomputable def active (x : Word) : Bool :=
  BinaryOptionalValue.active (pairBits (queryWord x,edgeWord x))
noncomputable def active_computes : PolyComputes (fun x => [active x]) :=
  (queryWord_computes.pair edgeWord_computes).comp BinaryOptionalValue.active_computes

noncomputable def erased (x : Word) : Word :=
  BinaryMatchingMask.erase (pairBits (edgeWord x,activeWord x))
noncomputable def inserted (x : Word) : Word :=
  BinaryMatchingMask.insert (pairBits (edgeWord x,selectedWord x))
noncomputable def remainder (x : Word) : Word :=
  BinaryMatchingMask.remainder (pairBits (edgeWord x,activeWord x))
noncomputable def erased_computes : PolyComputes erased :=
  (edgeWord_computes.pair activeWord_computes).comp BinaryMatchingMask.erase_computes
noncomputable def inserted_computes : PolyComputes inserted :=
  (edgeWord_computes.pair selectedWord_computes).comp BinaryMatchingMask.insert_computes
noncomputable def remainder_computes : PolyComputes remainder :=
  (edgeWord_computes.pair activeWord_computes).comp BinaryMatchingMask.remainder_computes

noncomputable def sameValue (test : Word → Word) (x : Word) : Bool :=
  wordEq (pairBits (BinaryOptionalValue.run test (pairBits (erased x,weightsWord x)),
    BinaryOptionalValue.run test (queryWord x)))
noncomputable def sameValue_computes {test : Word → Word} (ht : PolyComputes test) :
    PolyComputes (fun x => [sameValue test x]) :=
  (((erased_computes.pair weightsWord_computes).comp (BinaryOptionalValue.run_computes ht)).pair
    (queryWord_computes.comp (BinaryOptionalValue.run_computes ht))).comp wordEq_computes

noncomputable def operation (test : Word → Word) (x : Word) : Word :=
  if active x then
    if sameValue test x then pairBits (erased x,selectedWord x)
    else pairBits (remainder x,inserted x)
  else stateWord x
noncomputable def operation_computes {test : Word → Word} (ht : PolyComputes test) :
    PolyComputes (operation test) :=
  active_computes.cond
    ((sameValue_computes ht).cond (erased_computes.pair selectedWord_computes)
      (remainder_computes.pair inserted_computes)) stateWord_computes

theorem queryWord_input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    queryWord (input w e s) = context s.1 w := by
  simp only [queryWord,activeWord,stateWord,weightsWord,Function.comp_apply,input,stateCode,
    extractPrefix_pairBits,discardPrefix_pairBits,context]

theorem active_input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    active (input w e s) = decide (e ∈ s.1) := by
  rw [active,queryWord_input]
  simp only [edgeWord,Function.comp_apply,input,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [BinaryOptionalValue.active_input s.1 w e]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem erased_input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    erased (input w e s) = RationalMatrix.encode (maskMatrix (s.1.erase e)) := by
  simp only [erased,edgeWord,activeWord,stateWord,Function.comp_apply,input,stateCode,
    extractPrefix_pairBits,discardPrefix_pairBits]
  exact BinaryMatchingMask.erase_input s.1 e

theorem inserted_input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    inserted (input w e s) = RationalMatrix.encode (maskMatrix (insert e s.2)) := by
  simp only [inserted,edgeWord,selectedWord,stateWord,Function.comp_apply,input,stateCode,
    extractPrefix_pairBits,discardPrefix_pairBits]
  exact BinaryMatchingMask.insert_input s.2 e

theorem remainder_input (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    remainder (input w e s) =
      RationalMatrix.encode (maskMatrix (WeightedMatchingRecovery.compatibleRemainder Compatible s.1 e)) := by
  simp only [remainder,edgeWord,activeWord,stateWord,Function.comp_apply,input,stateCode,
    extractPrefix_pairBits,discardPrefix_pairBits]
  exact BinaryMatchingMask.remainder_input s.1 e

theorem sameValue_input (test : Word → Word) (ht : ThresholdContract test)
    (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    sameValue test (input w e s) = decide (rationalValue w (s.1.erase e)=rationalValue w s.1) := by
  rw [sameValue,erased_input,queryWord_input]
  simp only [weightsWord,input,extractPrefix_pairBits]
  change wordEq (pairBits (BinaryOptionalValue.run test (context (s.1.erase e) w),
    BinaryOptionalValue.run test (context s.1 w))) = _
  rw [BinaryOptionalValue.run_input test ht,BinaryOptionalValue.run_input test ht,wordEq_pair]
  simp only [rationalValue,BinaryMatchingMask.natural_bits_inj,Nat.cast_inj]

theorem operation_input (test : Word → Word) (ht : ThresholdContract test)
    (w : Pair n → ℤ) (e : Pair n) (s : Finset (Pair n) × Finset (Pair n)) :
    operation test (input w e s) = stateCode (ListMatchingRecovery.step Compatible (rationalValue w) s e) := by
  rw [operation,active_input,sameValue_input test ht,erased_input,inserted_input,remainder_input]
  simp only [selectedWord,stateWord,Function.comp_apply,input,stateCode,
    discardPrefix_pairBits,decide_eq_true_eq,ListMatchingRecovery.step]
  split_ifs <;> simp_all only

end UnifiedPSD.BinaryOptionalRecoveryStep
