import BinaryMatchingContext
import BinaryMatrixTransform
import BinaryCutCapacity

/-! # A concrete binary matrix from matching edge coordinates

For each matrix cell the machine scans the coordinate vector and sums its
unique matching upper-triangular entry. The two coordinate orders are
identified by the proved explicit equivalence, without an inverse lookup
oracle or a function-valued matrix supplied as executable input.
-/

namespace UnifiedPSD.BinaryPairMatrix

open OAI.BinaryMatching RationalMatchingCoordinates PairMatrixBridge
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool (wordEq wordEq_computes or_computes)
open scoped BigOperators

abbrev Word := List Bool
attribute [local irreducible] BinaryMatrixTransform.run BinaryPairCoordinates.run
  WordList.Indices.run WordList.Lookup.run WordList.mapWith BinaryEllipsoidInitial.run

variable {n : ℕ}

def input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) : Word :=
  pairBits (BinaryMatchingContext.code ε w K, RationalMatrix.rowEncode v)
def matrixCallback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) (i j : Fin n) : Word :=
  BinaryMatrixTransform.callback (input ε w K v) (0 : Matrix (Fin n) (Fin n) ℚ) i j

def outer : Word → Word := extractPrefix
def original : Word → Word := BinaryMatrixTransform.context ∘ outer
def vector : Word → Word := discardPrefix ∘ original
def order : Word → Word := BinaryMatchingContext.order ∘ extractPrefix ∘ original
def outputRow : Word → Word := BinaryMatrixTransform.row ∘ outer
def outputCol : Word → Word := BinaryMatrixTransform.col ∘ outer
noncomputable def outer_computes : PolyComputes outer := extractPrefix_computes
noncomputable def original_computes : PolyComputes original := outer_computes.comp BinaryMatrixTransform.context_computes
noncomputable def vector_computes : PolyComputes vector := original_computes.comp discardPrefix_computes
noncomputable def order_computes : PolyComputes order :=
  (original_computes.comp extractPrefix_computes).comp BinaryMatchingContext.order_computes
noncomputable def outputRow_computes : PolyComputes outputRow := outer_computes.comp BinaryMatrixTransform.row_computes
noncomputable def outputCol_computes : PolyComputes outputCol := outer_computes.comp BinaryMatrixTransform.col_computes
noncomputable def coordinate (x : Word) : Word := Lookup.run
  (pairBits (discardPrefix x, BinaryPairCoordinates.run (order x)))
noncomputable def coordinate_computes : PolyComputes coordinate :=
  (discardPrefix_computes.pair (order_computes.comp BinaryPairCoordinates.run_computes)).comp Lookup.run_computes
noncomputable def value (x : Word) : Word := Lookup.run (pairBits (discardPrefix x, vector x))
noncomputable def value_computes : PolyComputes value :=
  (discardPrefix_computes.pair vector_computes).comp Lookup.run_computes
noncomputable def chosen (x : Word) : Bool :=
  wordEq (pairBits (coordinate x, pairBits (outputRow x, outputCol x))) ||
    wordEq (pairBits (coordinate x, pairBits (outputCol x, outputRow x)))
noncomputable def chosen_computes : PolyComputes (fun x => [chosen x]) :=
  or_computes
    ((coordinate_computes.pair (outputRow_computes.pair outputCol_computes)).comp wordEq_computes)
    ((coordinate_computes.pair (outputCol_computes.pair outputRow_computes)).comp wordEq_computes)
noncomputable def term (x : Word) : Word := if chosen x then value x else BinaryRational.encode 0
noncomputable def term_computes : PolyComputes term :=
  chosen_computes.cond value_computes (const_computes (BinaryRational.encode 0))

private theorem pair_code_eq (e : Pair n) (i j : Fin n) :
    BinaryPairCoordinates.code e = pairBits (i.val.bits,j.val.bits) ↔ e.val=(i,j) := by
  constructor
  · intro h
    apply Prod.ext <;> apply Fin.ext
    · have hh := congrArg (fun x => BinaryArithmetic.value (extractPrefix x)) h
      simpa only [BinaryPairCoordinates.code, extractPrefix_pairBits, BinaryArithmetic.value_bits] using hh
    · have hh := congrArg (fun x => BinaryArithmetic.value (discardPrefix x)) h
      simpa only [BinaryPairCoordinates.code, discardPrefix_pairBits, BinaryArithmetic.value_bits] using hh
  · intro h
    change pairBits (e.val.1.val.bits,e.val.2.val.bits) = _
    rw [h]

theorem term_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ)
    (i j : Fin n) (k : Fin (dimension n)) :
    term (pairBits (matrixCallback ε w K v i j, k.val.bits)) = BinaryRational.encode
      (if (coordinateEquiv n k).val=(i,j) ∨ (coordinateEquiv n k).val=(j,i) then v k else 0) := by
  have ho : original (pairBits (matrixCallback ε w K v i j,k.val.bits)) = input ε w K v := by
    simp only [original, outer, Function.comp_apply, extractPrefix_pairBits, matrixCallback]
    exact BinaryMatrixTransform.context_callback _ _ i j
  have hr : outputRow (pairBits (matrixCallback ε w K v i j,k.val.bits)) = i.val.bits := by
    simp only [outputRow, outer, Function.comp_apply, extractPrefix_pairBits, matrixCallback,
      BinaryMatrixTransform.row, BinaryMatrixTransform.callback, discardPrefix_pairBits]
  have hc : outputCol (pairBits (matrixCallback ε w K v i j,k.val.bits)) = j.val.bits := by
    simp only [outputCol, outer, Function.comp_apply, extractPrefix_pairBits, matrixCallback,
      BinaryMatrixTransform.col, BinaryMatrixTransform.callback, discardPrefix_pairBits]
  unfold term chosen coordinate value vector order
  simp only [Function.comp_apply]
  rw [ho, hr, hc]
  simp only [input, extractPrefix_pairBits, discardPrefix_pairBits,
    BinaryMatchingContext.order_code, BinaryPairCoordinates.run_ofFn, RationalMatrix.rowEncode_eq, lookup_ofFn,
    BinaryFiniteBool.wordEq_pair, pair_code_eq, ← Bool.decide_or, decide_eq_true_eq]
  split_ifs <;> rfl

theorem symmetric_sum (v : Fin (dimension n) → ℚ) (i j : Fin n) :
    (∑ k, if (coordinateEquiv n k).val=(i,j) ∨ (coordinateEquiv n k).val=(j,i) then v k else 0) =
      symmetricMatrix (decode v) i j := by
  have hs := (coordinateEquiv n).sum_comp (fun e =>
    if e.val=(i,j) ∨ e.val=(j,i) then decode v e else 0)
  simp only [decode, Equiv.symm_apply_apply] at hs
  rw [hs]
  rcases lt_trichotomy i j with hij | hij | hij
  · let e : Pair n := ⟨(i,j),hij⟩
    have he : ∀ f : Pair n, (f.val=(i,j) ∨ f.val=(j,i)) ↔ f=e := by
      intro f
      constructor
      · intro h
        rcases h with h | h
        · exact Subtype.ext h
        · have hf := f.property
          rw [h] at hf
          exact False.elim (lt_asymm hij hf)
      · rintro rfl
        exact Or.inl rfl
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, symmetricMatrix, hij, dite_true]
    rfl
  · subst j
    have he : ∀ f : Pair n, f.val ≠ (i,i) := by
      intro f h
      have hf := f.property
      rw [h] at hf
      exact lt_irrefl _ hf
    simp [he, symmetricMatrix]
  · let e : Pair n := ⟨(j,i),hij⟩
    have he : ∀ f : Pair n, (f.val=(i,j) ∨ f.val=(j,i)) ↔ f=e := by
      intro f
      constructor
      · intro h
        rcases h with h | h
        · have hf := f.property
          rw [h] at hf
          exact False.elim (lt_asymm hij hf)
        · exact Subtype.ext h
      · rintro rfl
        exact Or.inr rfl
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, symmetricMatrix,
      not_lt_of_ge hij.le, dite_false, hij, dite_true]
    rfl

noncomputable def entry (x : Word) : Word := RationalArray.sumWords
  (mapWith term (pairBits (x, Indices.run (discardPrefix (BinaryMatrixTransform.context x)))))
noncomputable def entry_computes : PolyComputes entry :=
  ((id_computes.pair ((BinaryMatrixTransform.context_computes.comp discardPrefix_computes).comp Indices.run_computes)).comp
    (mapWith_computes term_computes)).comp RationalArray.sumWords_computes

theorem entry_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) (i j : Fin n) :
    entry (matrixCallback ε w K v i j) = BinaryRational.encode (symmetricMatrix (decode v) i j) := by
  unfold entry
  have hc : BinaryMatrixTransform.context (matrixCallback ε w K v i j) = input ε w K v :=
    BinaryMatrixTransform.context_callback _ _ i j
  rw [hc]
  simp only [input, discardPrefix_pairBits, RationalMatrix.rowEncode_eq, indices_ofFn, mapWith_ofFn]
  rw [show (fun k : Fin (dimension n) => term (pairBits (matrixCallback ε w K v i j,k.val.bits))) =
      (fun k => BinaryRational.encode (if (coordinateEquiv n k).val=(i,j) ∨
        (coordinateEquiv n k).val=(j,i) then v k else 0)) from funext (term_callback ε w K v i j)]
  rw [← RationalMatrix.rowEncode_eq, BinaryCutCapacity.sum_row, symmetric_sum]

noncomputable def zeroMatrix (x : Word) : Word := BinaryEllipsoidInitial.run
  (pairBits (BinaryMatchingContext.order (extractPrefix x), BinaryRational.encode 0))
noncomputable def zeroMatrix_computes : PolyComputes zeroMatrix :=
  ((extractPrefix_computes.comp BinaryMatchingContext.order_computes).pair
    (const_computes (BinaryRational.encode 0))).comp BinaryEllipsoidInitial.run_computes
noncomputable def run (x : Word) : Word := BinaryMatrixTransform.run entry (pairBits (x, zeroMatrix x))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair zeroMatrix_computes).comp (BinaryMatrixTransform.run_computes entry_computes)

theorem run_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) :
    run (input ε w K v) = RationalMatrix.encode (symmetricMatrix (decode v)) := by
  unfold run zeroMatrix
  have hn : BinaryMatchingContext.order (extractPrefix (input ε w K v)) = List.replicate n true := by
    simp [input]
  rw [hn]
  have hz := BinaryEllipsoidInitial.run_pack n 0
  simp only [zero_smul] at hz
  change BinaryEllipsoidInitial.run (pairBits (List.replicate n true, BinaryRational.encode 0)) = _ at hz
  rw [hz]
  exact BinaryMatrixTransform.run_pack entry _ _ _ (entry_callback ε w K v)

end UnifiedPSD.BinaryPairMatrix
