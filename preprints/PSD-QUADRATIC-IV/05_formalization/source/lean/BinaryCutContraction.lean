import BinaryCutCapacity
import BinaryGraphMaskOps

/-! # Complete binary contraction of a capacity matrix

The machine materializes every contracted entry using two verified matrix
loops for its fiber sum. The outer matrix loops include all n squared output
entries, so no matrix/function oracle is assumed.
-/

namespace UnifiedPSD.BinaryCutContraction

open OAI.BinaryMatching OAI.BinaryMatching.CutAlgebra OAI.BinaryMatching.OddCutParity
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryGraphMask (maskCode)
open BinaryFiniteBool (wordEq wordEq_computes and_computes)
open BinaryMatrixTransform (Word)
open scoped BigOperators

attribute [local irreducible] BinaryMatrixTransform.run BinaryMatrixTransform.entry
  BinaryCutCapacity.sumMatrix BinaryGraphMaskOps.contractVertex

variable {n : ℕ}

def input (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r : Fin n) : Word :=
  BinaryMatrixTransform.pack (pairBits (maskCode S, r.val.bits)) (fun i j => (c i j : ℚ))

def outputCallback (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r i j : Fin n) : Word :=
  BinaryMatrixTransform.callback (pairBits (maskCode S, r.val.bits)) (fun u v => (c u v : ℚ)) i j

def outer : Word → Word := BinaryMatrixTransform.context
def contraction : Word → Word := BinaryMatrixTransform.context ∘ outer
def region : Word → Word := extractPrefix ∘ contraction
def representative : Word → Word := discardPrefix ∘ contraction
def outputRow : Word → Word := BinaryMatrixTransform.row ∘ outer
def outputCol : Word → Word := BinaryMatrixTransform.col ∘ outer
noncomputable def outer_computes : PolyComputes outer := BinaryMatrixTransform.context_computes
noncomputable def contraction_computes : PolyComputes contraction := outer_computes.comp BinaryMatrixTransform.context_computes
noncomputable def region_computes : PolyComputes region := contraction_computes.comp extractPrefix_computes
noncomputable def representative_computes : PolyComputes representative := contraction_computes.comp discardPrefix_computes
noncomputable def outputRow_computes : PolyComputes outputRow := outer_computes.comp BinaryMatrixTransform.row_computes
noncomputable def outputCol_computes : PolyComputes outputCol := outer_computes.comp BinaryMatrixTransform.col_computes

noncomputable def image (index : Word → Word) (x : Word) : Word :=
  BinaryGraphMaskOps.contractVertex (pairBits (region x, pairBits (representative x, index x)))
noncomputable def image_computes {index : Word → Word} (hi : PolyComputes index) :
    PolyComputes (image index) :=
  (region_computes.pair (representative_computes.pair hi)).comp BinaryGraphMaskOps.contractVertex_computes

noncomputable def chosen (x : Word) : Bool :=
  wordEq (pairBits (image BinaryMatrixTransform.row x, outputRow x)) &&
    wordEq (pairBits (image BinaryMatrixTransform.col x, outputCol x))
noncomputable def chosen_computes : PolyComputes (fun x => [chosen x]) :=
  and_computes
    (((image_computes BinaryMatrixTransform.row_computes).pair outputRow_computes).comp wordEq_computes)
    (((image_computes BinaryMatrixTransform.col_computes).pair outputCol_computes).comp wordEq_computes)

noncomputable def term (x : Word) : Word :=
  if chosen x then BinaryMatrixTransform.entry x else BinaryRational.encode 0
noncomputable def term_computes : PolyComputes term :=
  chosen_computes.cond BinaryMatrixTransform.entry_computes (const_computes (BinaryRational.encode 0))

theorem chosen_callback (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r i j u v : Fin n) :
    chosen (BinaryMatrixTransform.callback (outputCallback c S r i j)
      (fun a b => (c a b : ℚ)) u v) = decide (contractMap S r u = i ∧ contractMap S r v = j) := by
  simp only [chosen, image, region, representative, contraction, outer, outputRow, outputCol,
    Function.comp_apply, outputCallback,
    extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryMatrixTransform.row, BinaryMatrixTransform.col, BinaryMatrixTransform.callback,
    BinaryMatrixTransform.context, BinaryMatrixTransform.pack,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMaskOps.contractVertex_input,
    BinaryFiniteBool.wordEq_pair, BinaryGraphMask.bits_eq_iff, ← Bool.decide_and]

theorem term_callback (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r i j u v : Fin n) :
    term (BinaryMatrixTransform.callback (outputCallback c S r i j) (fun a b => (c a b : ℚ)) u v) =
      BinaryRational.encode (if contractMap S r u = i ∧ contractMap S r v = j then (c u v : ℚ) else 0) := by
  rw [term, chosen_callback, BinaryMatrixTransform.entry_callback]
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

noncomputable def fiberSum (x : Word) : Word := BinaryCutCapacity.sumMatrix
  (BinaryMatrixTransform.run term (pairBits (x, BinaryMatrixTransform.matrix x)))
noncomputable def fiberSum_computes : PolyComputes fiberSum :=
  ((id_computes.pair BinaryMatrixTransform.matrix_computes).comp
    (BinaryMatrixTransform.run_computes term_computes)).comp BinaryCutCapacity.sumMatrix_computes

theorem fiberSum_callback (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r i j : Fin n) :
    fiberSum (outputCallback c S r i j) = BinaryRational.encode
      (∑ u, ∑ v, if contractMap S r u = i ∧ contractMap S r v = j then (c u v : ℚ) else 0) := by
  unfold fiberSum
  have hm : BinaryMatrixTransform.matrix (outputCallback c S r i j) =
      RationalMatrix.encode (fun u v => (c u v : ℚ)) := by
    simp only [outputCallback, BinaryMatrixTransform.matrix, BinaryMatrixTransform.callback,
      BinaryMatrixTransform.pack, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [hm]
  have hrun := BinaryMatrixTransform.run_pack term (outputCallback c S r i j) (fun u v => (c u v : ℚ))
    (fun u v => if contractMap S r u = i ∧ contractMap S r v = j then (c u v : ℚ) else 0)
    (term_callback c S r i j)
  change BinaryMatrixTransform.run term (pairBits (outputCallback c S r i j,
    RationalMatrix.encode (fun u v => (c u v : ℚ)))) = _ at hrun
  rw [hrun]
  exact BinaryCutCapacity.sumMatrix_encode _

noncomputable def diagonal (x : Word) : Bool :=
  wordEq (pairBits (BinaryMatrixTransform.row x, BinaryMatrixTransform.col x))
noncomputable def diagonal_computes : PolyComputes (fun x => [diagonal x]) :=
  (BinaryMatrixTransform.row_computes.pair BinaryMatrixTransform.col_computes).comp wordEq_computes
noncomputable def entry (x : Word) : Word := if diagonal x then BinaryRational.encode 0 else fiberSum x
noncomputable def entry_computes : PolyComputes entry :=
  diagonal_computes.cond (const_computes (BinaryRational.encode 0)) fiberSum_computes

theorem entry_callback (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r i j : Fin n) :
    entry (outputCallback c S r i j) = BinaryRational.encode (push c (contractMap S r) i j : ℚ) := by
  unfold entry diagonal
  simp only [outputCallback, BinaryMatrixTransform.row, BinaryMatrixTransform.col,
    BinaryMatrixTransform.callback, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryFiniteBool.wordEq_pair, BinaryGraphMask.bits_eq_iff, decide_eq_true_eq]
  change (if i = j then BinaryRational.encode 0 else fiberSum (outputCallback c S r i j)) = _
  by_cases hij : i = j
  · simp [hij, push]
  · rw [ite_eq_right hij, fiberSum_callback]
    simp only [push, hij, ite_false, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

noncomputable def run : Word → Word := BinaryMatrixTransform.run entry
noncomputable def run_computes : PolyComputes run := BinaryMatrixTransform.run_computes entry_computes

theorem run_input (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (r : Fin n) :
    run (input c S r) = RationalMatrix.encode (fun i j => (push c (contractMap S r) i j : ℚ)) := by
  exact BinaryMatrixTransform.run_pack entry _ _ _ (entry_callback c S r)

end UnifiedPSD.BinaryCutContraction
