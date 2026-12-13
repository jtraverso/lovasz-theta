import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Binary contextual entrywise transformation of a stored matrix

All row/column enumeration and result assembly are included in the machine.
The callback receives the immutable context, original matrix and both indices.
-/

namespace UnifiedPSD.BinaryMatrixTransform

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

attribute [local irreducible] WordList.mapWith WordList.Indices.run RationalMatrix.getEntry

abbrev Word := List Bool

def pack {n : ℕ} (ctx : Word) (A : Fin n → Fin n → ℚ) : Word :=
  pairBits (ctx, RationalMatrix.encode A)

def rowSource (x : Word) : Word := discardPrefix (extractPrefix x)
noncomputable def rowSource_computes : PolyComputes rowSource :=
  extractPrefix_computes.comp discardPrefix_computes

noncomputable def rowWords (op : Word → Word) (x : Word) : Word :=
  mapWith op (pairBits (x, Indices.run (rowSource x)))
noncomputable def rowWords_computes {op : Word → Word} (hop : PolyComputes op) :
    PolyComputes (rowWords op) :=
  PolyComputes.comp (f := fun x => pairBits (x, Indices.run (rowSource x)))
    (g := mapWith op)
    (id_computes.pair (rowSource_computes.comp Indices.run_computes))
    (mapWith_computes hop)

noncomputable def run (op : Word → Word) (x : Word) : Word :=
  mapWith (rowWords op) (pairBits (x, Indices.run (discardPrefix x)))
noncomputable def run_computes {op : Word → Word} (hop : PolyComputes op) :
    PolyComputes (run op) :=
  PolyComputes.comp (f := fun x => pairBits (x, Indices.run (discardPrefix x)))
    (g := mapWith (rowWords op))
    (id_computes.pair (discardPrefix_computes.comp Indices.run_computes))
    (mapWith_computes (rowWords_computes hop))

def callback {n : ℕ} (ctx : Word) (A : Fin n → Fin n → ℚ) (i j : Fin n) : Word :=
  pairBits (pairBits (pack ctx A, i.val.bits), j.val.bits)

theorem run_pack {n : ℕ} (op : Word → Word) (ctx : Word) (A B : Fin n → Fin n → ℚ)
    (hop : ∀ i j, op (callback ctx A i j) = BinaryRational.encode (B i j)) :
    run op (pack ctx A) = RationalMatrix.encode B := by
  unfold run
  simp only [pack, discardPrefix_pairBits, RationalMatrix.encode, indices_ofFn, mapWith_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold rowWords
  simp only [rowSource, extractPrefix_pairBits, discardPrefix_pairBits, indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j => op (callback ctx A i j))) = RationalMatrix.rowEncode (B i)
  simp only [hop, RationalMatrix.rowEncode_eq]

def context (x : Word) : Word := extractPrefix (extractPrefix (extractPrefix x))
def matrix (x : Word) : Word := discardPrefix (extractPrefix (extractPrefix x))
def row (x : Word) : Word := discardPrefix (extractPrefix x)
def col (x : Word) : Word := discardPrefix x
noncomputable def context_computes : PolyComputes context :=
  (extractPrefix_computes.comp extractPrefix_computes).comp extractPrefix_computes
noncomputable def matrix_computes : PolyComputes matrix :=
  (extractPrefix_computes.comp extractPrefix_computes).comp discardPrefix_computes
noncomputable def row_computes : PolyComputes row := extractPrefix_computes.comp discardPrefix_computes
noncomputable def col_computes : PolyComputes col := discardPrefix_computes

noncomputable def entry (x : Word) : Word :=
  RationalMatrix.getEntry (pairBits (pairBits (matrix x, row x), col x))
noncomputable def entry_computes : PolyComputes entry :=
  ((matrix_computes.pair row_computes).pair col_computes).comp RationalMatrix.getEntry_computes

@[simp] theorem context_callback {n : ℕ} (ctx : Word) (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    context (callback ctx A i j) = ctx := by simp [context, callback, pack]
@[simp] theorem entry_callback {n : ℕ} (ctx : Word) (A : Fin n → Fin n → ℚ) (i j : Fin n) :
    entry (callback ctx A i j) = BinaryRational.encode (A i j) := by
  simp only [entry, matrix, row, col, callback, pack, extractPrefix_pairBits, discardPrefix_pairBits]
  exact RationalMatrix.getEntry_encode A i j

end UnifiedPSD.BinaryMatrixTransform
