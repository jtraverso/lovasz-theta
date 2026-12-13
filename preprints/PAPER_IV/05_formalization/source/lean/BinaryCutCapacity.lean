import BinaryMatrixTransform
import BinaryGraphMask
import BinaryCapacityScaling

/-! # Exact binary cut evaluation with all matrix sums included -/

namespace UnifiedPSD.BinaryCutCapacity

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryMatrixTransform (Word)
open BinaryGraphMask (maskCode member member_computes)
open scoped BigOperators

attribute [local irreducible] WordList.mapWith BinaryMatrixTransform.run

theorem sum_row {n : ℕ} (v : Fin n → ℚ) :
    RationalArray.sumWords (RationalMatrix.rowEncode v) = BinaryRational.encode (∑ i, v i) := by
  have h := RationalArray.sumWords_encode (List.ofFn v)
  simpa only [RationalArray.encode, List.map_ofFn, List.sum_ofFn, RationalMatrix.rowEncode_eq, Function.comp_def] using h

noncomputable def rowSum (x : Word) : Word := RationalArray.sumWords (discardPrefix x)
noncomputable def rowSum_computes : PolyComputes rowSum :=
  discardPrefix_computes.comp RationalArray.sumWords_computes
noncomputable def sumMatrix (x : Word) : Word :=
  RationalArray.sumWords (mapWith rowSum (pairBits ([], x)))
noncomputable def sumMatrix_computes : PolyComputes sumMatrix :=
  (((const_computes []).pair id_computes).comp (mapWith_computes rowSum_computes)).comp
    RationalArray.sumWords_computes

theorem sumMatrix_encode {n : ℕ} (A : Fin n → Fin n → ℚ) :
    sumMatrix (RationalMatrix.encode A) = BinaryRational.encode (∑ i, ∑ j, A i j) := by
  simp only [sumMatrix, RationalMatrix.encode, mapWith_ofFn, rowSum, discardPrefix_pairBits, sum_row]
  simpa only [RationalMatrix.rowEncode_eq] using sum_row (fun i => ∑ j, A i j)

noncomputable def crossing (x : Word) : Bool :=
  member (pairBits (BinaryMatrixTransform.context x, BinaryMatrixTransform.row x)) &&
    !member (pairBits (BinaryMatrixTransform.context x, BinaryMatrixTransform.col x))
noncomputable def crossing_computes : PolyComputes (fun x => [crossing x]) :=
  BinaryFiniteBool.and_computes
    ((BinaryMatrixTransform.context_computes.pair BinaryMatrixTransform.row_computes).comp member_computes)
    (BinaryFiniteBool.not_computes
      ((BinaryMatrixTransform.context_computes.pair BinaryMatrixTransform.col_computes).comp member_computes))

noncomputable def term (x : Word) : Word :=
  if crossing x then BinaryMatrixTransform.entry x else BinaryRational.encode 0
noncomputable def term_computes : PolyComputes term :=
  crossing_computes.cond BinaryMatrixTransform.entry_computes (const_computes (BinaryRational.encode 0))

theorem term_callback {n : ℕ} (c : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (i j : Fin n) :
    term (BinaryMatrixTransform.callback (maskCode S) c i j) =
      BinaryRational.encode (if i ∈ S ∧ j ∉ S then c i j else 0) := by
  have hrow : BinaryMatrixTransform.row (BinaryMatrixTransform.callback (maskCode S) c i j) = i.val.bits := by
    simp only [BinaryMatrixTransform.row, BinaryMatrixTransform.callback, extractPrefix_pairBits, discardPrefix_pairBits]
  have hcol : BinaryMatrixTransform.col (BinaryMatrixTransform.callback (maskCode S) c i j) = j.val.bits := by
    simp only [BinaryMatrixTransform.col, BinaryMatrixTransform.callback, discardPrefix_pairBits]
  unfold term crossing
  rw [BinaryMatrixTransform.context_callback, hrow, hcol,
    BinaryGraphMask.member_maskCode, BinaryGraphMask.member_maskCode,
    BinaryMatrixTransform.entry_callback]
  simp only [← decide_not, ← Bool.decide_and, decide_eq_true_eq]
  split_ifs <;> rfl

noncomputable def run : Word → Word := sumMatrix ∘ BinaryMatrixTransform.run term
noncomputable def run_computes : PolyComputes run :=
  (BinaryMatrixTransform.run_computes term_computes).comp sumMatrix_computes

theorem run_pack {n : ℕ} (c : Fin n → Fin n → ℚ) (S : Finset (Fin n)) :
    run (BinaryMatrixTransform.pack (maskCode S) c) =
      BinaryRational.encode (∑ i ∈ S, ∑ j ∈ Sᶜ, c i j) := by
  unfold run
  simp only [Function.comp_apply]
  rw [BinaryMatrixTransform.run_pack term (maskCode S) c
    (fun i j => if i ∈ S ∧ j ∉ S then c i j else 0) (term_callback c S)]
  rw [sumMatrix_encode]
  congr 1
  symm
  simp only [ite_and]
  simp [Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro i _
  have hSc : Sᶜ = Finset.univ.filter (fun j => j ∉ S) := by ext j; simp
  rw [hSc, Finset.sum_filter]
  simp

theorem run_nat {n : ℕ} (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    run (BinaryMatrixTransform.pack (maskCode S) (fun i j => (c i j : ℚ))) =
      BinaryRational.encode (UnitFlow.cutCapacity c S : ℚ) := by
  rw [run_pack]
  simp only [UnitFlow.cutCapacity, Nat.cast_sum]

end UnifiedPSD.BinaryCutCapacity
