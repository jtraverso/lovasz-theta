import BinaryOptionalEncoding
import BinaryThresholdSearch
import BinaryResidualIteration

/-! # Exact signed optional-matching values on the binary machine

The program scans the actual pair coordinates, sums absolute integer
weights on the active edges, and runs the verified natural bisection.
Only the threshold decision machine remains a composition parameter.
-/

namespace UnifiedPSD.BinaryOptionalValue
open scoped BigOperators
open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryOptionalEncoding RationalMatchingCoordinates

abbrev Word := List Bool

attribute [local irreducible] RationalMatrix.getEntry WordList.mapWith
  BinaryPairCoordinates.run BinaryResidualIteration.listRuler BinaryThresholdSearch.run

def maskWord : Word → Word := extractPrefix ∘ extractPrefix
def weightsWord : Word → Word := discardPrefix ∘ extractPrefix
def firstWord : Word → Word := extractPrefix ∘ discardPrefix
def secondWord : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def maskWord_computes : PolyComputes maskWord := extractPrefix_computes.comp extractPrefix_computes
noncomputable def weightsWord_computes : PolyComputes weightsWord := extractPrefix_computes.comp discardPrefix_computes
noncomputable def firstWord_computes : PolyComputes firstWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def secondWord_computes : PolyComputes secondWord := discardPrefix_computes.comp discardPrefix_computes

noncomputable def entry (matrix : Word → Word) (x : Word) : Word :=
  RationalMatrix.getEntry (pairBits (pairBits (matrix x,firstWord x),secondWord x))
noncomputable def entry_computes {matrix : Word → Word} (hm : PolyComputes matrix) : PolyComputes (entry matrix) :=
  ((hm.pair firstWord_computes).pair secondWord_computes).comp RationalMatrix.getEntry_computes

noncomputable def nonpositive (x : Word) : Bool := decide (BinaryRational.decode (entry maskWord x) ≤ 0)
noncomputable def nonpositive_computes : PolyComputes (fun x => [nonpositive x]) := by
  have h := ((RatOps.ofWords (entry_computes maskWord_computes)).pair (RatOps.const 0)).comp
    BinaryRational.leWords_computes
  simpa only [nonpositive,Function.comp_def,BinaryRational.leWords_pair] using h
noncomputable def active (x : Word) : Bool := !nonpositive x
noncomputable def active_computes : PolyComputes (fun x => [active x]) :=
  not_computes nonpositive_computes

noncomputable def magnitude (x : Word) : Word :=
  BinaryRational.encode (value (extractPrefix (entry weightsWord x)).tail : ℚ)
noncomputable def magnitude_computes : PolyComputes magnitude :=
  RatOps.nat (((entry_computes weightsWord_computes).comp extractPrefix_computes).comp WordOperations.tail_computes)

noncomputable def term (x : Word) : Word := if active x then magnitude x else BinaryRational.encode 0
noncomputable def term_computes : PolyComputes term := active_computes.cond magnitude_computes (RatOps.const 0)

variable {n : ℕ}

theorem active_input (A : Finset (Pair n)) (w : Pair n → ℤ) (e : Pair n) :
    active (pairBits (context A w,BinaryPairCoordinates.code e)) = decide (e ∈ A) := by
  simp only [active,nonpositive,entry,maskWord,firstWord,secondWord,Function.comp_apply,context,
    BinaryPairCoordinates.code,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.getEntry_encode,BinaryRational.decode_encode,maskMatrix_at]
  by_cases h : e ∈ A <;> simp [h]

theorem magnitude_input (A : Finset (Pair n)) (w : Pair n → ℤ) (e : Pair n) :
    magnitude (pairBits (context A w,BinaryPairCoordinates.code e)) =
      BinaryRational.encode ((w e).natAbs : ℚ) := by
  simp only [magnitude,entry,weightsWord,firstWord,secondWord,Function.comp_apply,context,
    BinaryPairCoordinates.code,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.getEntry_encode,weightMatrix_at,BinaryRational.encode,Signed.encode,
    Rat.num_intCast,List.tail_cons,value_bits]

theorem term_input (A : Finset (Pair n)) (w : Pair n → ℤ) (e : Pair n) :
    term (pairBits (context A w,BinaryPairCoordinates.code e)) =
      BinaryRational.encode ((if e ∈ A then (w e).natAbs else 0 : ℕ) : ℚ) := by
  simp only [term,active_input,magnitude_input,decide_eq_true_eq]
  split_ifs <;> rfl

noncomputable def coordinates (x : Word) : Word :=
  BinaryPairCoordinates.run (BinaryResidualIteration.listRuler (extractPrefix x))
noncomputable def coordinates_computes : PolyComputes coordinates :=
  (extractPrefix_computes.comp BinaryResidualIteration.listRuler_computes).comp BinaryPairCoordinates.run_computes

theorem coordinates_input (A : Finset (Pair n)) (w : Pair n → ℤ) :
    coordinates (context A w) = WordList.encode
      (List.ofFn (fun i : Fin (dimension n) => BinaryPairCoordinates.code (coordinateEquiv n i))) := by
  simp only [coordinates,context,extractPrefix_pairBits,RationalMatrix.encode,
    BinaryResidualIteration.listRuler_encode,List.length_ofFn,BinaryPairCoordinates.run_ofFn]

noncomputable def terms (x : Word) : Word := mapWith term (pairBits (x,coordinates x))
noncomputable def terms_computes : PolyComputes terms :=
  (id_computes.pair coordinates_computes).comp (mapWith_computes term_computes)

theorem terms_input (A : Finset (Pair n)) (w : Pair n → ℤ) :
    terms (context A w) = RationalArray.encode (List.ofFn (fun i : Fin (dimension n) =>
      ((if coordinateEquiv n i ∈ A then (w (coordinateEquiv n i)).natAbs else 0 : ℕ) : ℚ))) := by
  rw [terms,coordinates_input,mapWith_ofFn]
  simp only [term_input,RationalArray.encode,List.map_ofFn,Function.comp_def]

theorem sum_coordinates (A : Finset (Pair n)) (w : Pair n → ℤ) :
    (∑ i : Fin (dimension n),if coordinateEquiv n i ∈ A then (w (coordinateEquiv n i)).natAbs else 0) =
      OptionalMatchingValue.weightMass A w := by
  rw [(coordinateEquiv n).sum_comp (fun e => if e ∈ A then (w e).natAbs else 0)]
  unfold OptionalMatchingValue.weightMass
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

noncomputable def massWord (x : Word) : Word := (extractPrefix (RationalArray.sumWords (terms x))).tail
noncomputable def massWord_computes : PolyComputes massWord :=
  ((terms_computes.comp RationalArray.sumWords_computes).comp extractPrefix_computes).comp WordOperations.tail_computes

theorem massWord_input (A : Finset (Pair n)) (w : Pair n → ℤ) :
    massWord (context A w) = (OptionalMatchingValue.weightMass A w).bits := by
  rw [massWord,terms_input,RationalArray.sumWords_encode,List.sum_ofFn]
  have hsum : (∑ i : Fin (dimension n),
      ((if coordinateEquiv n i ∈ A then (w (coordinateEquiv n i)).natAbs else 0 : ℕ) : ℚ)) =
        (OptionalMatchingValue.weightMass A w : ℚ) := by
    exact_mod_cast sum_coordinates A w
  rw [hsum]
  simp only [BinaryRational.encode,extractPrefix_pairBits,Signed.encode,Rat.num_natCast,
    Int.natAbs_natCast,List.tail_cons]

noncomputable def prepare (x : Word) : Word :=
  pairBits (x,pairBits ((0:ℕ).bits,(value (massWord x)+1).bits))
noncomputable def prepare_computes : PolyComputes prepare :=
  id_computes.pair ((const_computes (0:ℕ).bits).pair
    (NatOps.add massWord_computes (const_computes (1:ℕ).bits)))

noncomputable def run (test : Word → Word) : Word → Word := BinaryThresholdSearch.run test ∘ prepare
noncomputable def run_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (run test) :=
  prepare_computes.comp (BinaryThresholdSearch.run_computes ht)

theorem run_input (test : Word → Word) (ht : ThresholdContract test)
    (A : Finset (Pair n)) (w : Pair n → ℤ) :
    run test (context A w) = (OptionalMatchingValue.value A w).bits := by
  have hprep : prepare (context A w) = BinaryThresholdSearch.input (context A w) 0
      (OptionalMatchingValue.weightMass A w+1) := by
    simp only [prepare,massWord_input,value_bits,BinaryThresholdSearch.input]
  rw [run,Function.comp_apply,hprep,BinaryThresholdSearch.run_input (context A w) test
    (fun k => OptionalMatchingValue.decideThreshold A w (k : ℤ)) (ht n A w)]
  rfl

end UnifiedPSD.BinaryOptionalValue
