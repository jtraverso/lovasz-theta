import BinaryOptionalRecoveryStep

/-! # Polynomial matching reconstruction with materialized masks

The coordinate list is scanned once. All accumulator entries stay zero or
one, so the bounded binary fold has a quadratic storage allowance in its
actual input length. The exact decision machine is a composition parameter.
-/

namespace UnifiedPSD.BinaryOptionalRecovery
open scoped BigOperators
open OAI.BinaryMatching SortedMatchingDoubling OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryOptionalEncoding BinaryOptionalRecoveryStep OptionalMatchingAlgorithm
open RationalMatchingCoordinates

abbrev Word := List Bool
variable {n : ℕ}
local instance : LinearOrder (Pair n) := edgeOrder n
local instance : DecidableEq (Pair n) := (edgeOrder n).toDecidableEq

attribute [local irreducible] WordList.Fold.run BinaryOptionalRecoveryStep.operation
  BinaryOptionalValue.coordinates BinaryOptionalValue.run BinaryMatrixTransform.run

def selected (A : Finset (Pair n)) (w : Pair n → ℤ) : Finset (Pair n) :=
  (ListMatchingRecovery.run Compatible (rationalValue w) (coordinateList n) A ∅).2

theorem selected_correct (A : Finset (Pair n)) (w : Pair n → ℤ) :
    selected A w ⊆ A ∧ IsMatching (selected A w) ∧
      (∑ e ∈ selected A w,w e) = (OptionalMatchingValue.value A w : ℤ) := by
  have hc := ListMatchingRecovery.run_correct Compatible compatible_symm
    (fun e => (w e : ℚ)) (rationalValue w) (rationalValue_correct w) (coordinateList n) A
    (by
      intro e _
      apply List.mem_toFinset.mpr
      rw [←BinaryPairCoordinates.ofFn_coordinateEquiv]
      exact List.mem_ofFn.mpr ((coordinateEquiv n).surjective e))
  have hf := (feasible_iff A (selected A w)).mp hc.2.1
  refine ⟨hf.1,hf.2,?_⟩
  have hq : (∑ e ∈ selected A w,(w e : ℚ)) = (OptionalMatchingValue.value A w : ℚ) := hc.2.2
  exact_mod_cast hq

theorem mask_entry_binary (A : Finset (Pair n)) (i j : Fin n) :
    maskMatrix A i j=0 ∨ maskMatrix A i j=1 := by
  unfold maskMatrix pairMatrix
  split_ifs <;> simp_all
  all_goals tauto

theorem mask_length (A : Finset (Pair n)) :
    (RationalMatrix.encode (maskMatrix A)).length ≤ 28*n*n+2*n := by
  have hrow (i : Fin n) : (RationalMatrix.rowEncode (maskMatrix A i)).length ≤ 14*n := by
    rw [RationalMatrix.rowEncode_eq]
    have h := encode_le_bound (List.ofFn (fun j => BinaryRational.encode (maskMatrix A i j))) 6 (by
      intro w hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      rcases mask_entry_binary A i j with hj | hj <;> rw [hj] <;> decide)
    simpa only [List.length_ofFn,Nat.mul_comm] using h
  have h := encode_le_bound (List.ofFn (fun i => RationalMatrix.rowEncode (maskMatrix A i))) (14*n) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hrow i)
  simp only [List.length_ofFn] at h
  change (WordList.encode (List.ofFn (fun i => RationalMatrix.rowEncode (maskMatrix A i)))).length ≤ _
  convert h using 1; ring

theorem state_length (s : Finset (Pair n) × Finset (Pair n)) :
    (stateCode s).length ≤ 84*n*n+6*n+1 := by
  have h0 := mask_length s.1
  have h1 := mask_length s.2
  rw [stateCode,pairBits_length]
  dsimp only
  nlinarith

theorem n_le_matrix_length (A : Fin n → Fin n → ℚ) : n ≤ (RationalMatrix.encode A).length := by
  have h := length_le_encode (List.ofFn (fun i => RationalMatrix.rowEncode (A i)))
  simpa only [List.length_ofFn,RationalMatrix.encode] using h

theorem fold_input (test : Word → Word) (ht : ThresholdContract test) (w : Pair n → ℤ)
    (es : List (Pair n)) (s : Finset (Pair n) × Finset (Pair n)) :
    (es.map BinaryPairCoordinates.code).foldl
      (Fold.operation (operation test) (RationalMatrix.encode (weightMatrix w))) (stateCode s) =
      stateCode (es.foldl (ListMatchingRecovery.step Compatible (rationalValue w)) s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.foldl_cons,Fold.operation]
    rw [show pairBits (RationalMatrix.encode (weightMatrix w),
      pairBits (BinaryPairCoordinates.code e,stateCode s))=BinaryOptionalRecoveryStep.input w e s from rfl,
      operation_input test ht]
    exact ih _

noncomputable def storagePoly : Polynomial ℕ := 1000*(Polynomial.X+1)^2

theorem fold_run_input (test : Word → Word) (ht : ThresholdContract test) (w : Pair n → ℤ)
    (es : List (Pair n)) (s : Finset (Pair n) × Finset (Pair n)) :
    Fold.run (operation test) storagePoly
      (Fold.pack (WordList.encode (es.map BinaryPairCoordinates.code))
        (RationalMatrix.encode (weightMatrix w)) (stateCode s)) =
      stateCode (es.foldl (ListMatchingRecovery.step Compatible (rationalValue w)) s) := by
  rw [Fold.run_encode (operation test) storagePoly _ _ _ (84*n*n+6*n+1) ?_ ?_,fold_input test ht]
  · intro k
    rw [←List.map_take,fold_input test ht]
    exact state_length _
  · let N := (Fold.pack (WordList.encode (es.map BinaryPairCoordinates.code))
      (RationalMatrix.encode (weightMatrix w)) (stateCode s)).length
    have hn : n ≤ N := by
      have h := n_le_matrix_length (weightMatrix w)
      dsimp only [N]
      rw [Fold.length_pack]
      omega
    have hl : (WordList.encode (es.map BinaryPairCoordinates.code)).length ≤ N := by
      dsimp only [N]
      rw [Fold.length_pack]
      omega
    have hw : (RationalMatrix.encode (weightMatrix w)).length ≤ N := by
      dsimp only [N]
      rw [Fold.length_pack]
      omega
    change 2*(WordList.encode (es.map BinaryPairCoordinates.code)).length+
      2*(RationalMatrix.encode (weightMatrix w)).length+(84*n*n+6*n+1)+2 ≤ storagePoly.eval N
    simp only [storagePoly,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    have hn2 : n*n ≤ N*N := Nat.mul_le_mul hn hn
    nlinarith

noncomputable def zeroMask (x : Word) : Word :=
  BinaryMatrixTransform.run (fun _ => BinaryRational.encode 0) (pairBits ([],extractPrefix x))
noncomputable def zeroMask_computes : PolyComputes zeroMask :=
  ((const_computes []).pair extractPrefix_computes).comp
    (BinaryMatrixTransform.run_computes (const_computes (BinaryRational.encode 0)))

theorem zeroMask_input (A : Finset (Pair n)) (w : Pair n → ℤ) :
    zeroMask (context A w) = RationalMatrix.encode (maskMatrix (∅ : Finset (Pair n))) := by
  simp only [zeroMask,context,extractPrefix_pairBits]
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp [maskMatrix,pairMatrix]

noncomputable def prepare (x : Word) : Word :=
  Fold.pack (BinaryOptionalValue.coordinates x) (discardPrefix x) (pairBits (extractPrefix x,zeroMask x))
noncomputable def prepare_computes : PolyComputes prepare :=
  BinaryOptionalValue.coordinates_computes.pair
    (discardPrefix_computes.pair (extractPrefix_computes.pair zeroMask_computes))

theorem prepare_input (A : Finset (Pair n)) (w : Pair n → ℤ) :
    prepare (context A w) = Fold.pack (WordList.encode ((coordinateList n).map BinaryPairCoordinates.code))
      (RationalMatrix.encode (weightMatrix w)) (stateCode (A,∅)) := by
  rw [prepare,zeroMask_input]
  have hc : BinaryOptionalValue.coordinates (context A w) =
      WordList.encode ((coordinateList n).map BinaryPairCoordinates.code) := by
    simp only [BinaryOptionalValue.coordinates,context,extractPrefix_pairBits,RationalMatrix.encode,
      BinaryResidualIteration.listRuler_encode,List.length_ofFn]
    exact BinaryPairCoordinates.run_input n
  rw [hc]
  simp only [context,extractPrefix_pairBits,discardPrefix_pairBits,stateCode]

noncomputable def recover (test : Word → Word) : Word → Word :=
  discardPrefix ∘ Fold.run (operation test) storagePoly ∘ prepare
noncomputable def recover_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (recover test) :=
  (prepare_computes.comp (Fold.run_computes (operation_computes ht) storagePoly)).comp discardPrefix_computes

theorem recover_input (test : Word → Word) (ht : ThresholdContract test)
    (A : Finset (Pair n)) (w : Pair n → ℤ) :
    recover test (context A w) = RationalMatrix.encode (maskMatrix (selected A w)) := by
  simp only [recover,Function.comp_apply]
  rw [prepare_input,fold_run_input test ht]
  simp only [stateCode,discardPrefix_pairBits,selected,ListMatchingRecovery.run]

noncomputable def run (test : Word → Word) (x : Word) : Word :=
  pairBits (BinaryRational.encode (value (BinaryOptionalValue.run test x) : ℚ),recover test x)
noncomputable def run_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (run test) :=
  (RatOps.nat (BinaryOptionalValue.run_computes ht)).pair (recover_computes ht)

theorem run_input (test : Word → Word) (ht : ThresholdContract test)
    (A : Finset (Pair n)) (w : Pair n → ℤ) :
    run test (context A w) = pairBits (BinaryRational.encode (OptionalMatchingValue.value A w : ℚ),
      RationalMatrix.encode (maskMatrix (selected A w))) := by
  rw [run,BinaryOptionalValue.run_input test ht,recover_input test ht,value_bits]

end UnifiedPSD.BinaryOptionalRecovery
