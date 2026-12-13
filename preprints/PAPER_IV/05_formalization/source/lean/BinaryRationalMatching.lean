import BinaryOptionalRecovery
import BinaryRationalDenominator
import RationalOptionalMatching

/-! # Exact rational matching by a polynomial binary composition

The scale is the product of the reduced denominators of the distinct
stored matrix values, computed by `BinaryRationalDenominator.matrixRun`.
The integer matching machine receives the resulting integral matrix. Its
selected incidence matrix is retained and its value is divided by the same
positive scale. This module makes no choice of a real PSD matrix.
-/

namespace UnifiedPSD.BinaryRationalMatching
open scoped BigOperators
open OAI.BinaryMatching SortedMatchingDoubling OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open BinaryOptionalEncoding CommonDenominatorBounds

abbrev Word := List Bool
variable {n : ℕ}

attribute [local irreducible] BinaryRationalDenominator.matrixRun BinaryMatrixTransform.run
  BinaryOptionalRecovery.run

def denominator (w : Pair n → ℚ) : ℕ :=
  commonDenominator (BinaryRationalDenominator.matrixEntries (pairMatrix w)).toFinset

theorem denominator_pos (w : Pair n → ℚ) : 0 < denominator w := commonDenominator_pos _

theorem matrixEntries_mem (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    A i j ∈ BinaryRationalDenominator.matrixEntries A := by
  apply List.mem_flatten.mpr
  refine ⟨List.ofFn (fun j => A i j),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

def integerWeight (w : Pair n → ℚ) (e : Pair n) : ℤ := ((denominator w : ℚ)*w e).num

theorem integerWeight_eq (w : Pair n → ℚ) (e : Pair n) :
    (integerWeight w e : ℚ) = (denominator w : ℚ)*w e := by
  have hm : w e ∈ (BinaryRationalDenominator.matrixEntries (pairMatrix w)).toFinset := by
    rw [←pairMatrix_at w e]
    exact List.mem_toFinset.mpr (matrixEntries_mem _ _ _)
  obtain ⟨z,hz⟩ := input_scaledIntegral _ hm
  change (denominator w : ℚ)*w e=(z : ℚ) at hz
  change (((denominator w : ℚ)*w e).num : ℚ)=_
  rw [hz,Rat.num_intCast]

theorem integerMatrix (w : Pair n → ℚ) :
    weightMatrix (integerWeight w) = fun i j => (denominator w : ℚ)*pairMatrix w i j := by
  funext i j
  apply BinaryMatchingMask.pairMatrix_transform _ _ (fun _ _ q => (denominator w : ℚ)*q)
  · intro i j q
    rfl
  · intro i
    exact mul_zero _
  · exact integerWeight_eq w

def selected (A : Finset (Pair n)) (w : Pair n → ℚ) : Finset (Pair n) :=
  BinaryOptionalRecovery.selected A (integerWeight w)

def optimum (A : Finset (Pair n)) (w : Pair n → ℚ) : ℚ :=
  (OptionalMatchingValue.value A (integerWeight w) : ℚ)/denominator w

theorem score_scaled (w : Pair n → ℚ) (M : Finset (Pair n)) :
    ((∑ e ∈ M,integerWeight w e : ℤ) : ℚ) = (denominator w : ℚ)*(∑ e ∈ M,w e) := by
  simp only [Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => integerWeight_eq w e)

theorem selected_correct (A : Finset (Pair n)) (w : Pair n → ℚ) :
    selected A w ⊆ A ∧ IsMatching (selected A w) ∧
    (∑ e ∈ selected A w,w e)=optimum A w ∧
    ∀ M,M⊆A → IsMatching M → (∑ e ∈ M,w e) ≤ optimum A w := by
  have hD : (0 : ℚ) < denominator w := by exact_mod_cast denominator_pos w
  obtain ⟨hsub,hmatch,hscore⟩ := BinaryOptionalRecovery.selected_correct A (integerWeight w)
  refine ⟨hsub,hmatch,?_,?_⟩
  · apply (eq_div_iff hD.ne').mpr
    have hs : ((∑ e ∈ selected A w,integerWeight w e : ℤ) : ℚ) =
        (OptionalMatchingValue.value A (integerWeight w) : ℚ) := by exact_mod_cast hscore
    rw [score_scaled] at hs
    simpa only [mul_comm] using hs
  · intro M hMA hM
    apply (le_div_iff₀ hD).mpr
    have hs := (OptionalMatchingValue.value_correct A (integerWeight w)).2 M hMA hM
    have hs' : ((∑ e ∈ M,integerWeight w e : ℤ) : ℚ) ≤
        (OptionalMatchingValue.value A (integerWeight w) : ℚ) := by exact_mod_cast hs
    rw [score_scaled] at hs'
    simpa only [mul_comm] using hs'

theorem optimum_eq (A : Finset (Pair n)) (w : Pair n → ℚ) :
    optimum A w = RationalOptionalMatching.value A w := by
  obtain ⟨hsub,hmatch,hscore,hmax⟩ := selected_correct A w
  obtain ⟨⟨M,hMA,hM,hm⟩,hub⟩ := RationalOptionalMatching.value_correct A w
  apply le_antisymm
  · rw [←hscore]
    exact hub _ hsub hmatch
  · rw [←hm]
    exact hmax _ hMA hM

def input (A : Finset (Pair n)) (w : Pair n → ℚ) : Word :=
  pairBits (RationalMatrix.encode (maskMatrix A),RationalMatrix.encode (pairMatrix w))

noncomputable def denominatorWord : Word → Word := BinaryRationalDenominator.matrixRun ∘ discardPrefix
noncomputable def denominatorWord_computes : PolyComputes denominatorWord :=
  discardPrefix_computes.comp BinaryRationalDenominator.matrixRun_computes
theorem denominatorWord_input (A : Finset (Pair n)) (w : Pair n → ℚ) :
    denominatorWord (input A w) = (denominator w).bits := by
  simp only [denominatorWord,Function.comp_apply,input,discardPrefix_pairBits,
    BinaryRationalDenominator.matrixRun_input,denominator]

noncomputable def scaleEntry (x : Word) : Word :=
  BinaryRational.encode ((value (BinaryMatrixTransform.context x) : ℚ)*
    BinaryRational.decode (BinaryMatrixTransform.entry x))
noncomputable def scaleEntry_computes : PolyComputes scaleEntry :=
  RatOps.mul (RatOps.nat BinaryMatrixTransform.context_computes)
    (RatOps.ofWords BinaryMatrixTransform.entry_computes)

noncomputable def scaledMatrix (x : Word) : Word :=
  BinaryMatrixTransform.run scaleEntry (pairBits (denominatorWord x,discardPrefix x))
noncomputable def scaledMatrix_computes : PolyComputes scaledMatrix :=
  (denominatorWord_computes.pair discardPrefix_computes).comp
    (BinaryMatrixTransform.run_computes scaleEntry_computes)

theorem scaledMatrix_input (A : Finset (Pair n)) (w : Pair n → ℚ) :
    scaledMatrix (input A w) = RationalMatrix.encode (weightMatrix (integerWeight w)) := by
  rw [scaledMatrix,denominatorWord_input]
  simp only [input,discardPrefix_pairBits]
  rw [integerMatrix]
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [scaleEntry,BinaryMatrixTransform.context_callback,BinaryMatrixTransform.entry_callback,
    value_bits,BinaryRational.decode_encode]

noncomputable def prepare (x : Word) : Word := pairBits (extractPrefix x,scaledMatrix x)
noncomputable def prepare_computes : PolyComputes prepare := extractPrefix_computes.pair scaledMatrix_computes
theorem prepare_input (A : Finset (Pair n)) (w : Pair n → ℚ) :
    prepare (input A w) = context A (integerWeight w) := by
  rw [prepare,scaledMatrix_input]
  simp only [input,context,extractPrefix_pairBits]

noncomputable def result (test : Word → Word) : Word → Word := BinaryOptionalRecovery.run test ∘ prepare
noncomputable def result_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (result test) :=
  prepare_computes.comp (BinaryOptionalRecovery.run_computes ht)
theorem result_input (test : Word → Word) (ht : ThresholdContract test)
    (A : Finset (Pair n)) (w : Pair n → ℚ) :
    result test (input A w) = pairBits (
      BinaryRational.encode (OptionalMatchingValue.value A (integerWeight w) : ℚ),
      RationalMatrix.encode (maskMatrix (selected A w))) := by
  rw [result,Function.comp_apply,prepare_input,BinaryOptionalRecovery.run_input test ht]
  rfl

noncomputable def run (test : Word → Word) (x : Word) : Word :=
  pairBits (BinaryRational.encode (BinaryRational.decode (extractPrefix (result test x))/
    (value (denominatorWord x) : ℚ)),discardPrefix (result test x))
noncomputable def run_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (run test) := by
  have h := (RatOps.mul (RatOps.ofWords ((result_computes ht).comp extractPrefix_computes))
    (RatOps.inv (RatOps.nat denominatorWord_computes))).pair
      ((result_computes ht).comp discardPrefix_computes)
  change PolyComputes (fun x => pairBits (BinaryRational.encode
    (BinaryRational.decode (extractPrefix (result test x))/(value (denominatorWord x) : ℚ)),
    discardPrefix (result test x)))
  simpa only [Function.comp_apply,div_eq_mul_inv] using h

theorem run_input (test : Word → Word) (ht : ThresholdContract test)
    (A : Finset (Pair n)) (w : Pair n → ℚ) :
    run test (input A w) = pairBits (BinaryRational.encode (RationalOptionalMatching.value A w),
      RationalMatrix.encode (maskMatrix (selected A w))) := by
  rw [run,result_input test ht,denominatorWord_input]
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,BinaryRational.decode_encode,value_bits]
  rw [←optimum, optimum_eq]

end UnifiedPSD.BinaryRationalMatching
