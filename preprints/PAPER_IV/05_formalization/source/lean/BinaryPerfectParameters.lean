import BinaryOracleWeakSolve
import BinaryMatchingContext
import BinaryResidualIteration
import OAI.Combinatorics.KMedianRecovery.Encoding.Encode

/-! # Exact binary preparation of weighted perfect-matching decision

The only numerical inputs are the integer weight matrix and integer target.
The coordinate vector, total weight magnitude, relaxation parameter,
precision exponent, dimension, initial radius and iteration context are
all computed by polynomial word machines.
-/

namespace UnifiedPSD.BinaryPerfectParameters

open scoped BigOperators
open OAI.BinaryMatching RationalMatchingCoordinates WeightedPerfectParameters
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.UnaryResources
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool

attribute [local irreducible] WordList.mapWith WordList.Lookup.run RationalMatrix.getEntry
  BinaryPairCoordinates.run IntegerArray.sumWords BinaryOracleWeakSolve.run

variable {n : ℕ}

def matrix (w : Pair n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if h : i<j then (w ⟨(i,j),h⟩ : ℚ) else 0

def input (w : Pair n → ℤ) (K : ℤ) : Word :=
  pairBits (RationalMatrix.encode (matrix w),BinaryRational.encode (K:ℚ))

def weights : Word → Word := extractPrefix
def target : Word → Word := discardPrefix
noncomputable def weights_computes : PolyComputes weights := extractPrefix_computes
noncomputable def target_computes : PolyComputes target := discardPrefix_computes

noncomputable def order (x : Word) : Word := BinaryResidualIteration.listRuler (weights x)
noncomputable def order_computes : PolyComputes order :=
  weights_computes.comp BinaryResidualIteration.listRuler_computes

@[simp] theorem order_input (w : Pair n → ℤ) (K : ℤ) :
    order (input w K) = List.replicate n true := by
  simp only [order,input,weights,extractPrefix_pairBits,RationalMatrix.encode,
    BinaryResidualIteration.listRuler_encode,List.length_ofFn]

noncomputable def coordinates : Word → Word := BinaryPairCoordinates.run ∘ order
noncomputable def coordinates_computes : PolyComputes coordinates :=
  order_computes.comp BinaryPairCoordinates.run_computes

@[simp] theorem coordinates_input (w : Pair n → ℤ) (K : ℤ) :
    coordinates (input w K) = WordList.encode
      (List.ofFn (fun i : Fin (dimension n) => BinaryPairCoordinates.code (coordinateEquiv n i))) := by
  rw [coordinates,Function.comp_apply,order_input,BinaryPairCoordinates.run_ofFn]

noncomputable def entry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (extractPrefix x,extractPrefix (discardPrefix x)),discardPrefix (discardPrefix x)))
noncomputable def entry_computes : PolyComputes entry :=
  ((extractPrefix_computes.pair (discardPrefix_computes.comp extractPrefix_computes)).pair
    (discardPrefix_computes.comp discardPrefix_computes)).comp RationalMatrix.getEntry_computes

@[simp] theorem entry_input (w : Pair n → ℤ) (e : Pair n) :
    entry (pairBits (RationalMatrix.encode (matrix w),BinaryPairCoordinates.code e)) =
      BinaryRational.encode (w e : ℚ) := by
  simp only [entry,BinaryPairCoordinates.code,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.getEntry_encode,matrix,e.property,dite_true]

noncomputable def vector (x : Word) : Word := mapWith entry (pairBits (weights x,coordinates x))
noncomputable def vector_computes : PolyComputes vector :=
  (weights_computes.pair coordinates_computes).comp (mapWith_computes entry_computes)

@[simp] theorem vector_input (w : Pair n → ℤ) (K : ℤ) :
    vector (input w K) = RationalMatrix.rowEncode (fun i => (w (coordinateEquiv n i) : ℚ)) := by
  rw [vector,coordinates_input]
  simp only [weights,input,extractPrefix_pairBits,mapWith_ofFn,entry_input,RationalMatrix.rowEncode_eq]

def numAbs (x : Word) : Word := (extractPrefix x).tail
noncomputable def numAbs_computes : PolyComputes numAbs :=
  extractPrefix_computes.comp WordOperations.tail_computes

@[simp] theorem numAbs_encode (q : ℚ) : numAbs (BinaryRational.encode q) = q.num.natAbs.bits := by
  simp only [numAbs,BinaryRational.encode,extractPrefix_pairBits,Signed.encode,List.tail_cons]

def absEntry (x : Word) : Word := Signed.encode (value (numAbs (discardPrefix x)) : ℤ)
noncomputable def absEntry_computes : PolyComputes absEntry :=
  Signed.cast_computes (discardPrefix_computes.comp numAbs_computes)

noncomputable def absTerms (x : Word) : Word := mapWith absEntry (pairBits ([],vector x))
noncomputable def absTerms_computes : PolyComputes absTerms :=
  ((const_computes []).pair vector_computes).comp (mapWith_computes absEntry_computes)

@[simp] theorem absTerms_input (w : Pair n → ℤ) (K : ℤ) :
    absTerms (input w K) = IntegerArray.encode
      (List.ofFn (fun i : Fin (dimension n) => ((w (coordinateEquiv n i)).natAbs : ℤ))) := by
  rw [absTerms,vector_input,RationalMatrix.rowEncode_eq,mapWith_ofFn]
  simp only [absEntry,discardPrefix_pairBits,numAbs_encode,Rat.num_intCast,value_bits,
    IntegerArray.encode,List.map_ofFn,Function.comp_def]

noncomputable def massBits (x : Word) : Word := (IntegerArray.sumWords (absTerms x)).tail
noncomputable def massBits_computes : PolyComputes massBits :=
  (absTerms_computes.comp IntegerArray.sumWords_computes).comp WordOperations.tail_computes

@[simp] theorem massBits_input (w : Pair n → ℤ) (K : ℤ) :
    massBits (input w K) = (∑ e, (w e).natAbs).bits := by
  rw [massBits,absTerms_input,IntegerArray.sumWords_encode,List.sum_ofFn]
  have he : (∑ i : Fin (dimension n), ((w (coordinateEquiv n i)).natAbs : ℤ)) =
      ((∑ e : Pair n, (w e).natAbs : ℕ) : ℤ) := by
    rw [←Nat.cast_sum]
    congr 1
    exact (coordinateEquiv n).sum_comp (fun e => (w e).natAbs)
  rw [he]
  simp only [Signed.encode,List.tail_cons,Int.natAbs_natCast]

noncomputable def budgetBits (x : Word) : Word := (1+value (massBits x)).bits
noncomputable def budgetBits_computes : PolyComputes budgetBits := by
  have h := NatOps.add (const_computes (1:ℕ).bits) massBits_computes
  unfold budgetBits
  simpa only [value_bits] using h

@[simp] theorem budgetBits_input (w : Pair n → ℤ) (K : ℤ) :
    budgetBits (input w K) = (weightBudget w).bits := by
  simp only [budgetBits,massBits_input,value_bits,weightBudget]

noncomputable def orderBits : Word → Word := lengthBits ∘ order
noncomputable def orderBits_computes : PolyComputes orderBits := order_computes.comp lengthBits_computes
@[simp] theorem orderBits_input (w : Pair n → ℤ) (K : ℤ) : orderBits (input w K) = n.bits := by
  simp only [orderBits,Function.comp_apply,order_input,lengthBits_eq,List.length_replicate]

noncomputable def squareBits (x : Word) : Word := (value (orderBits x)*value (orderBits x)).bits
noncomputable def squareBits_computes : PolyComputes squareBits := NatOps.mul orderBits_computes orderBits_computes
noncomputable def repairBits (x : Word) : Word := (2+10*value (squareBits x)).bits
noncomputable def repairBits_computes : PolyComputes repairBits := by
  have h := NatOps.add (const_computes (2:ℕ).bits)
    (NatOps.mul (const_computes (10:ℕ).bits) squareBits_computes)
  unfold repairBits
  simpa only [value_bits] using h
noncomputable def inverseRadiusBits (x : Word) : Word :=
  (16*value (squareBits x)*value (repairBits x)*value (budgetBits x)).bits
noncomputable def inverseRadiusBits_computes : PolyComputes inverseRadiusBits := by
  have h := NatOps.mul (NatOps.mul
    (NatOps.mul (const_computes (16:ℕ).bits) squareBits_computes) repairBits_computes) budgetBits_computes
  unfold inverseRadiusBits
  simpa only [value_bits] using h

@[simp] theorem inverseRadiusBits_input (w : Pair n → ℤ) (K : ℤ) :
    inverseRadiusBits (input w K) = (inverseRadiusBound w).bits := by
  simp only [inverseRadiusBits,squareBits,repairBits,orderBits_input,budgetBits_input,value_bits,
    inverseRadiusBound_formula,pow_two]

def rulerOfLength (x : Word) : Word := RepeatedAppend.copies x.length [true]
noncomputable def rulerOfLength_computes : PolyComputes rulerOfLength :=
  copy_computes id_computes (const_computes [true])
theorem rulerOfLength_eq (x : Word) : rulerOfLength x = List.replicate x.length true := by
  rw [rulerOfLength,show [true]=List.replicate 1 true from rfl,copies_replicate,Nat.mul_one]

noncomputable def precision : Word → Word := rulerOfLength ∘ inverseRadiusBits
noncomputable def precision_computes : PolyComputes precision :=
  inverseRadiusBits_computes.comp rulerOfLength_computes
@[simp] theorem precision_input (w : Pair n → ℤ) (K : ℤ) :
    precision (input w K) = List.replicate (radiusBits w) true := by
  simp only [precision,Function.comp_apply,inverseRadiusBits_input,rulerOfLength_eq,radiusBits,
    Nat.size_eq_bits_len]

noncomputable def epsilonWords (x : Word) : Word := BinaryRational.encode
  (1/(8*(value (repairBits x):ℚ)*(value (budgetBits x):ℚ)))
noncomputable def epsilonWords_computes : PolyComputes epsilonWords :=
  RatOps.div (RatOps.const 1)
    (RatOps.mul (RatOps.mul (RatOps.const 8) (RatOps.nat repairBits_computes))
      (RatOps.nat budgetBits_computes))
@[simp] theorem epsilonWords_input (w : Pair n → ℤ) (K : ℤ) :
    epsilonWords (input w K) = BinaryRational.encode (epsilon w) := by
  simp only [epsilonWords,repairBits,squareBits,orderBits_input,budgetBits_input,value_bits,
    epsilon_formula,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_two]

noncomputable def context (x : Word) : Word :=
  pairBits (order x,pairBits (vector x,pairBits (epsilonWords x,target x)))
noncomputable def context_computes : PolyComputes context :=
  order_computes.pair (vector_computes.pair (epsilonWords_computes.pair target_computes))
@[simp] theorem context_input (w : Pair n → ℤ) (K : ℤ) :
    context (input w K) = BinaryMatchingContext.code (epsilon w) w K := by
  rw [context,order_input,vector_input,epsilonWords_input]
  simp only [target,input,discardPrefix_pairBits,BinaryMatchingContext.code]

noncomputable def dimensionWord (x : Word) : Word := BinaryResidualIteration.listRuler (coordinates x)
noncomputable def dimensionWord_computes : PolyComputes dimensionWord :=
  coordinates_computes.comp BinaryResidualIteration.listRuler_computes
@[simp] theorem dimensionWord_input (w : Pair n → ℤ) (K : ℤ) :
    dimensionWord (input w K) = List.replicate (dimension n) true := by
  simp only [dimensionWord,coordinates_input,BinaryResidualIteration.listRuler_encode,List.length_ofFn]

noncomputable def prepared (x : Word) : Word :=
  pairBits (dimensionWord x,pairBits (precision x,pairBits (dimensionWord x,
    pairBits (lengthBits (dimensionWord x),context x))))
noncomputable def prepared_computes : PolyComputes prepared :=
  dimensionWord_computes.pair (precision_computes.pair (dimensionWord_computes.pair
    ((dimensionWord_computes.comp lengthBits_computes).pair context_computes)))
@[simp] theorem prepared_input (w : Pair n → ℤ) (K : ℤ) :
    prepared (input w K) = BinaryOracleWeakSolve.input (BinaryMatchingContext.code (epsilon w) w K)
      (dimension n) (radiusBits w) (dimension n) (dimension n) := by
  simp only [prepared,dimensionWord_input,precision_input,context_input,lengthBits_eq,
    List.length_replicate,BinaryOracleWeakSolve.input]

noncomputable def solution (sepWord : Word → Word) : Word → Word :=
  BinaryOracleWeakSolve.run sepWord ∘ prepared
noncomputable def solution_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (solution sepWord) := prepared_computes.comp (BinaryOracleWeakSolve.run_computes hs)

theorem solution_input (sepWord : Word → Word) (w : Pair n → ℤ) (K : ℤ)
    (heven : Even n) (hn : 4≤n)
    (hs : BinaryOracleEllipsoidStep.Represents sepWord (BinaryMatchingContext.code (epsilon w) w K)
      (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))) :
    solution sepWord (input w K) = WordList.Find.optionEncode
      ((WeightedPerfectDecision.solution w K heven hn).map RationalMatrix.rowEncode) := by
  rw [solution,Function.comp_apply,prepared_input]
  exact BinaryOracleWeakSolve.run_matching sepWord _ w K heven hn hs

noncomputable def run (sepWord : Word → Word) (x : Word) : Word :=
  [!(decide (solution sepWord x = []))]
noncomputable def run_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (run sepWord) :=
  not_computes ((solution_computes hs).comp isEmpty_computes)

theorem run_input (sepWord : Word → Word) (w : Pair n → ℤ) (K : ℤ)
    (heven : Even n) (hn : 4≤n)
    (hs : BinaryOracleEllipsoidStep.Represents sepWord (BinaryMatchingContext.code (epsilon w) w K)
      (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))) :
    run sepWord (input w K) = [WeightedPerfectDecision.decideThreshold w K heven hn] := by
  rw [run,solution_input sepWord w K heven hn hs]
  cases hsol : WeightedPerfectDecision.solution w K heven hn <;>
    simp [WeightedPerfectDecision.decideThreshold,hsol,WordList.Find.optionEncode]

end UnifiedPSD.BinaryPerfectParameters
