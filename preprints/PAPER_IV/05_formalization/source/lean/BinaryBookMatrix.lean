import BinaryBookRecord
import BinaryBookGraphInput
import BinaryMatrixTransform
import BookOutputTransport
import BinaryPayloadDecode

/-! # Rational squared matrix of one computed selected-book optimizer -/

namespace UnifiedPSD.BinaryBookMatrix
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryFiniteBool BinaryGraphMask BookDirect

attribute [local irreducible] BinaryBookPadded.run BinaryBookGraphInput.run
  BinaryMatrixTransform.run BinaryBookRecord.leaf BinaryBookRecord.field

def book : Word → Word := extractPrefix ∘ BinaryMatrixTransform.context
def record : Word → Word := discardPrefix ∘ BinaryMatrixTransform.context
def mask : Word → Word := BinaryBookGraphInput.maskWord ∘ book
def vertex (column : Bool) : Word → Word := if column then BinaryMatrixTransform.col else BinaryMatrixTransform.row
def hub (second : Bool) : Word → Word :=
  if second then BinaryGraphQuery.secondWord ∘ book else BinaryGraphQuery.firstWord ∘ book
noncomputable def book_computes : PolyComputes book := BinaryMatrixTransform.context_computes.comp extractPrefix_computes
noncomputable def record_computes : PolyComputes record := BinaryMatrixTransform.context_computes.comp discardPrefix_computes
noncomputable def mask_computes : PolyComputes mask := book_computes.comp BinaryBookGraphInput.maskWord_computes
noncomputable def vertex_computes (column : Bool) : PolyComputes (vertex column) := by
  cases column
  · exact BinaryMatrixTransform.row_computes
  · exact BinaryMatrixTransform.col_computes
noncomputable def hub_computes (second : Bool) : PolyComputes (hub second) := by
  cases second
  · exact book_computes.comp BinaryGraphQuery.firstWord_computes
  · exact book_computes.comp BinaryGraphQuery.secondWord_computes

def equalVertex (x : Word) : Bool := wordEq (pairBits (vertex false x,vertex true x))
noncomputable def equalVertex_computes : PolyComputes (fun x => [equalVertex x]) :=
  ((vertex_computes false).pair (vertex_computes true)).comp wordEq_computes
def isHub (second column : Bool) (x : Word) : Bool := wordEq (pairBits (vertex column x,hub second x))
noncomputable def isHub_computes (second column : Bool) : PolyComputes (fun x => [isHub second column x]) :=
  ((vertex_computes column).pair (hub_computes second)).comp wordEq_computes
noncomputable def selected (column : Bool) (x : Word) : Bool := member (pairBits (mask x,vertex column x))
noncomputable def selected_computes (column : Bool) : PolyComputes (fun x => [selected column x]) :=
  (mask_computes.pair (vertex_computes column)).comp member_computes
noncomputable def leaf (side column : Bool) (x : Word) : Word :=
  BinaryBookRecord.leaf side (pairBits (record x,vertex column x))
noncomputable def leaf_computes (side column : Bool) : PolyComputes (leaf side column) :=
  (record_computes.pair (vertex_computes column)).comp (BinaryBookRecord.leaf_computes side)
noncomputable def coupling : Word → Word := BinaryBookRecord.field 4 ∘ record
noncomputable def coupling_computes : PolyComputes coupling := record_computes.comp (BinaryBookRecord.field_computes 4)

noncomputable def offDiagonal (x : Word) : Word :=
  if isHub false false x then
    if isHub true true x then coupling x else leaf false true x
  else if isHub true false x then
    if isHub false true x then coupling x else leaf true true x
  else if isHub false true x then leaf false false x
  else if isHub true true x then leaf true false x
  else BinaryRational.encode 0
noncomputable def offDiagonal_computes : PolyComputes offDiagonal :=
  (isHub_computes false false).cond
    ((isHub_computes true true).cond coupling_computes (leaf_computes false true))
    ((isHub_computes true false).cond
      ((isHub_computes false true).cond coupling_computes (leaf_computes true true))
      ((isHub_computes false true).cond (leaf_computes false false)
        ((isHub_computes true true).cond (leaf_computes true false) (const_computes (BinaryRational.encode 0)))))

noncomputable def entry (x : Word) : Word := if equalVertex x then BinaryRational.encode 1
  else if selected false x && selected true x then offDiagonal x else BinaryRational.encode 0
noncomputable def entry_computes : PolyComputes entry := equalVertex_computes.cond
  (const_computes (BinaryRational.encode 1))
  ((and_computes (selected_computes false) (selected_computes true)).cond
    offDiagonal_computes (const_computes (BinaryRational.encode 0)))

def context {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (a b : Fin n) (r : Word) : Word :=
  pairBits (BinaryBookGraphInput.input W S a b,r)

theorem parsers {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (a b u v : Fin n) (r : Word) :
    let x := BinaryMatrixTransform.callback (context W S a b r) W u v
    book x = BinaryBookGraphInput.input W S a b ∧ record x = r ∧ mask x = maskCode S ∧
      vertex false x = u.val.bits ∧ vertex true x = v.val.bits ∧
      hub false x = a.val.bits ∧ hub true x = b.val.bits := by
  simp only [book,record,mask,vertex,hub,context,BinaryMatrixTransform.callback,
    BinaryMatrixTransform.pack,BinaryMatrixTransform.context,BinaryMatrixTransform.row,
    BinaryMatrixTransform.col,BinaryBookGraphInput.input,BinaryBookGraphInput.maskWord,
    BinaryGraphQuery.input,BinaryGraphMask.input,BinaryGraphQuery.firstWord,
    BinaryGraphQuery.secondWord,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    Bool.false_eq_true,ite_true,ite_false,and_self]

theorem entry_record {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (a b u v : Fin n) (hab : a ≠ b) (A C : Fin n → ℚ) (d : ℚ) (i j : Fin (2+n)) :
    entry (BinaryMatrixTransform.callback
      (context W S a b (BinaryBookPair.recordCode (pad A) (pad C) d (i,j))) W u v) =
      BinaryRational.encode (BookOutputTransport.squaredMatrix a b S
        (BinaryBookPadded.pairOutput A C d i j) u v) := by
  obtain ⟨_,hr,hm,hu,hv,ha,hb⟩ := parsers W S a b u v
    (BinaryBookPair.recordCode (pad A) (pad C) d (i,j))
  simp only [entry,equalVertex,selected,offDiagonal,isHub,leaf,coupling,
    Function.comp_apply,hr,hm,hu,hv,ha,hb,wordEq_pair,bits_eq_iff,member_maskCode,
    ← Bool.decide_and,decide_eq_true_eq,BinaryBookRecord.leaf_record,
    BinaryBookRecord.coupling_record,Bool.false_eq_true,ite_true,ite_false]
  have he (x y : Fin n) : BookPaddedOptimizer.vertex a b x = BookPaddedOptimizer.vertex a b y ↔ x = y :=
    (BookPaddedOptimizer.vertex_injective a b).eq_iff
  by_cases huv : u = v
  · subst v
    simp only [BookOutputTransport.squaredMatrix,BookDirectMatrix.squaredMatrix,ite_true]
    split_ifs <;> rfl
  · by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S
    all_goals
      by_cases hua : u = a <;> by_cases hub : u = b <;>
        by_cases hva : v = a <;> by_cases hvb : v = b <;>
        simp_all [BookOutputTransport.squaredMatrix,BookDirectMatrix.squaredMatrix,
          BookPaddedOptimizer.vertex]

noncomputable def outputRecord : Word → Word := BinaryBookPadded.run ∘ BinaryBookGraphInput.run
noncomputable def outputRecord_computes : PolyComputes outputRecord :=
  BinaryBookGraphInput.run_computes.comp BinaryBookPadded.run_computes
noncomputable def run (x : Word) : Word := BinaryMatrixTransform.run entry
  (pairBits (pairBits (x,outputRecord x),BinaryGraphQuery.matrixWord x))
noncomputable def run_computes : PolyComputes run :=
  ((id_computes.pair outputRecord_computes).pair BinaryGraphQuery.matrixWord_computes).comp
    (BinaryMatrixTransform.run_computes entry_computes)

theorem run_record {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (a b : Fin n) (hab : a ≠ b) (A C : Fin n → ℚ) (d : ℚ) (i j : Fin (2+n))
    (hr : outputRecord (BinaryBookGraphInput.input W S a b) =
      BinaryBookPair.recordCode (pad A) (pad C) d (i,j)) :
    run (BinaryBookGraphInput.input W S a b) = RationalMatrix.encode
      (BookOutputTransport.squaredMatrix a b S (BinaryBookPadded.pairOutput A C d i j)) := by
  rw [run,hr,BinaryBookGraphInput.matrix_input]
  apply BinaryMatrixTransform.run_pack
  intro u v
  exact entry_record W S a b u v hab A C d i j

theorem run_encoded {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (a b : Fin n) (hab : a ≠ b) :
    ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      run (BinaryBookGraphInput.input W S a b) = RationalMatrix.encode Q := by
  let A := BinaryBookGraphInput.leafWeight false W S a b
  let C := BinaryBookGraphInput.leafWeight true W S a b
  let d := if a∈S ∧ b∈S then W a b else 0
  obtain ⟨i,j,_,hr,_⟩ := BinaryBookPadded.run_realized A C d
  refine ⟨BookOutputTransport.squaredMatrix a b S (BinaryBookPadded.pairOutput A C d i j),?_⟩
  apply run_record W S a b hab A C d i j
  rw [outputRecord,Function.comp_apply,BinaryBookGraphInput.run_input]
  exact hr

theorem run_decode {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (a b : Fin n) (hab : a ≠ b) :
    run (BinaryBookGraphInput.input W S a b) = RationalMatrix.encode
      (BinaryPayloadDecode.matrix n (run (BinaryBookGraphInput.input W S a b))) := by
  obtain ⟨Q,hQ⟩ := run_encoded W S a b hab
  rw [hQ]
  exact congrArg RationalMatrix.encode (BinaryPayloadDecode.matrix_encode Q).symm

end UnifiedPSD.BinaryBookMatrix
