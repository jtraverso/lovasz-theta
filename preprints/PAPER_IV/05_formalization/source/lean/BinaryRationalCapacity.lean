import BinaryRationalDenominator
import BinaryMatrixTransform
import RationalOddSeparation

/-! # Exact binary clearing of rational capacities

The common denominator is the product attached to the set of distinct
rational input values, exactly as in `RationalOddSeparation`. The matrix
transformation computes the numerator's nonnegative part entry by entry.
-/

namespace UnifiedPSD.BinaryRationalCapacity

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryMatrixTransform (Word)

attribute [local irreducible] BinaryMatrixTransform.run BinaryMatrixTransform.entry
  BinaryRationalDenominator.matrixRun

variable {n : ℕ}

theorem entries_eq (c : Fin n → Fin n → ℚ) :
    (BinaryRationalDenominator.matrixEntries c).toFinset = RationalOddSeparation.entries c := by
  ext q
  simp only [BinaryRationalDenominator.matrixEntries, List.mem_toFinset, List.mem_flatten,
    RationalOddSeparation.entries, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨row,hrow,hq⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
    exact ⟨(i,j),hj⟩
  · rintro ⟨⟨i,j⟩,h⟩
    exact ⟨List.ofFn (fun k => c i k), List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_ofFn.mpr ⟨j,h⟩⟩

theorem denominator_input (c : Fin n → Fin n → ℚ) :
    BinaryRationalDenominator.matrixRun (RationalMatrix.encode c) =
      (RationalOddSeparation.denominator c).bits := by
  rw [BinaryRationalDenominator.matrixRun_input, entries_eq]
  rfl

/-- Canonical binary natural numerator, with negative numerators replaced by zero. -/
def numeratorNat (x : Word) : Word :=
  if Signed.sign (BinaryRational.numerator x) then [] else (BinaryRational.numerator x).tail
noncomputable def numeratorNat_computes : PolyComputes numeratorNat :=
  (BinaryRational.numerator_computes.comp Signed.sign_computes).cond (const_computes [])
    (BinaryRational.numerator_computes.comp tail_computes)

theorem numeratorNat_encode (q : ℚ) : numeratorNat (BinaryRational.encode q) = q.num.toNat.bits := by
  simp only [numeratorNat, BinaryRational.numerator, BinaryRational.encode, extractPrefix_pairBits]
  cases h : q.num with
  | ofNat k => simp [Signed.sign, Signed.encode]
  | negSucc k => simp [Signed.sign, Signed.encode]

noncomputable def product (x : Word) : Word := BinaryRational.encode
  ((BinaryArithmetic.value (BinaryMatrixTransform.context x) : ℚ) *
    BinaryRational.decode (BinaryMatrixTransform.entry x))
noncomputable def product_computes : PolyComputes product :=
  RatOps.mul (RatOps.nat BinaryMatrixTransform.context_computes) (RatOps.ofWords BinaryMatrixTransform.entry_computes)
noncomputable def term (x : Word) : Word := BinaryRational.encode
  (BinaryArithmetic.value (numeratorNat (product x)) : ℚ)
noncomputable def term_computes : PolyComputes term := RatOps.nat (product_computes.comp numeratorNat_computes)

theorem term_callback (c : Fin n → Fin n → ℚ) (i j : Fin n) :
    term (BinaryMatrixTransform.callback (RationalOddSeparation.denominator c).bits c i j) =
      BinaryRational.encode (RationalOddSeparation.capacity c i j : ℚ) := by
  simp only [term, product, BinaryMatrixTransform.context_callback, BinaryArithmetic.value_bits,
    BinaryMatrixTransform.entry_callback, BinaryRational.decode_encode, numeratorNat_encode]
  rfl

noncomputable def prepared (x : Word) : Word := pairBits (BinaryRationalDenominator.matrixRun x, x)
noncomputable def prepared_computes : PolyComputes prepared := BinaryRationalDenominator.matrixRun_computes.pair id_computes
noncomputable def run : Word → Word := BinaryMatrixTransform.run term ∘ prepared
noncomputable def run_computes : PolyComputes run := prepared_computes.comp (BinaryMatrixTransform.run_computes term_computes)

theorem run_input (c : Fin n → Fin n → ℚ) :
    run (RationalMatrix.encode c) = RationalMatrix.encode (fun i j => (RationalOddSeparation.capacity c i j : ℚ)) := by
  unfold run
  simp only [Function.comp_apply, prepared, denominator_input]
  exact BinaryMatrixTransform.run_pack term _ c _ (term_callback c)

end UnifiedPSD.BinaryRationalCapacity
