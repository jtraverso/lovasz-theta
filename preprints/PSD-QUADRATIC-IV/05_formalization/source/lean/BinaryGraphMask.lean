import BinaryFiniteBool
import GraphResidualConnectivity
import GraphBlockGraphs

/-! # Polynomial binary masking of graphs on the ambient vertex type

A subset is a list of singleton Boolean words in vertex order. Masking
retains the dimension and sets every row/column outside the subset to zero.
-/

namespace UnifiedPSD.BinaryGraphMask

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool GraphBlockGraphs

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run RationalMatrix.getEntry

variable {n : ℕ}

def maskCode (S : Finset (Fin n)) : Word :=
  WordList.encode (List.ofFn (fun v : Fin n => [decide (v ∈ S)]))

def input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) : Word :=
  pairBits (RationalMatrix.encode A,maskCode S)

noncomputable def member (x : Word) : Bool :=
  decodeBit (Lookup.run (pairBits (discardPrefix x,extractPrefix x)))
noncomputable def member_computes : PolyComputes (fun x => [member x]) :=
  readBit_computes ((discardPrefix_computes.pair extractPrefix_computes).comp Lookup.run_computes)

@[simp] theorem member_maskCode (S : Finset (Fin n)) (v : Fin n) :
    member (pairBits (maskCode S,v.val.bits)) = decide (v ∈ S) := by
  simp only [member, extractPrefix_pairBits, discardPrefix_pairBits, maskCode,
    lookup_ofFn, decodeBit_single]

theorem maskCode_injective : Function.Injective (maskCode (n := n)) := by
  intro S T h
  ext v
  have he := congrArg (fun w => member (pairBits (w,v.val.bits))) h
  simp only [member_maskCode] at he
  simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp he)

@[simp] theorem maskCode_eq_iff (S T : Finset (Fin n)) : maskCode S = maskCode T ↔ S = T :=
  maskCode_injective.eq_iff

noncomputable def eraseEntry (x : Word) : Bool :=
  member (pairBits (extractPrefix (extractPrefix x),discardPrefix x)) &&
    !wordEq (pairBits (discardPrefix (extractPrefix x),discardPrefix x))
noncomputable def eraseEntry_computes : PolyComputes (fun x => [eraseEntry x]) :=
  and_computes
    (((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp
      member_computes)
    (not_computes (((extractPrefix_computes.comp discardPrefix_computes).pair
      discardPrefix_computes).comp wordEq_computes))

noncomputable def erase (x : Word) : Word :=
  mapWith (fun y => [eraseEntry y]) (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def erase_computes : PolyComputes erase :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes eraseEntry_computes)

theorem bits_eq_iff (a b : Fin n) : a.val.bits = b.val.bits ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    have he := congrArg value h
    simpa only [value_bits] using he
  · rintro rfl
    rfl

@[simp] theorem erase_input (S : Finset (Fin n)) (v : Fin n) :
    erase (pairBits (maskCode S,v.val.bits)) = maskCode (S.erase v) := by
  simp only [erase, extractPrefix_pairBits, maskCode, indices_ofFn, mapWith_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext u
  simp only [eraseEntry, extractPrefix_pairBits, discardPrefix_pairBits]
  change [member (pairBits (maskCode S,u.val.bits)) &&
    !wordEq (pairBits (v.val.bits,u.val.bits))] = [decide (u ∈ S.erase v)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [member_maskCode,wordEq_pair,bits_eq_iff,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Finset.mem_erase]
  tauto

/-- Matrix context, row index, column index. -/
def matrixContext : Word → Word := extractPrefix ∘ extractPrefix
def rowIndex : Word → Word := discardPrefix ∘ extractPrefix
def columnIndex : Word → Word := discardPrefix
noncomputable def matrixContext_computes : PolyComputes matrixContext :=
  extractPrefix_computes.comp extractPrefix_computes
noncomputable def rowIndex_computes : PolyComputes rowIndex :=
  extractPrefix_computes.comp discardPrefix_computes
noncomputable def columnIndex_computes : PolyComputes columnIndex := discardPrefix_computes

noncomputable def entryValue (x : Word) : Word :=
  RationalMatrix.getEntry (pairBits
    (pairBits (extractPrefix (matrixContext x),rowIndex x),columnIndex x))
noncomputable def entryValue_computes : PolyComputes entryValue :=
  (((matrixContext_computes.comp extractPrefix_computes).pair rowIndex_computes).pair
    columnIndex_computes).comp RationalMatrix.getEntry_computes

noncomputable def bothMembers (x : Word) : Bool :=
  member (pairBits (discardPrefix (matrixContext x),rowIndex x)) &&
    member (pairBits (discardPrefix (matrixContext x),columnIndex x))
noncomputable def bothMembers_computes : PolyComputes (fun x => [bothMembers x]) :=
  and_computes
    (((matrixContext_computes.comp discardPrefix_computes).pair rowIndex_computes).comp
      member_computes)
    (((matrixContext_computes.comp discardPrefix_computes).pair columnIndex_computes).comp
      member_computes)

noncomputable def entry (x : Word) : Word :=
  if bothMembers x then entryValue x else BinaryRational.encode 0
noncomputable def entry_computes : PolyComputes entry :=
  bothMembers_computes.cond entryValue_computes (const_computes (BinaryRational.encode 0))

@[simp] theorem entry_input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n))
    (i j : Fin n) :
    entry (pairBits (pairBits (input A S,i.val.bits),j.val.bits)) =
      BinaryRational.encode (if i ∈ S ∧ j ∈ S then A i j else 0) := by
  simp only [entry, bothMembers, entryValue, input, matrixContext, rowIndex, columnIndex,
    Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits,
    member_maskCode, RationalMatrix.getEntry_encode, ← Bool.decide_and, decide_eq_true_eq]
  split_ifs <;> rfl

noncomputable def rowInput (x : Word) : Word :=
  pairBits (x,Indices.run (extractPrefix (extractPrefix x)))
noncomputable def rowInput_computes : PolyComputes rowInput :=
  id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp Indices.run_computes)
noncomputable def row (x : Word) : Word := mapWith entry (rowInput x)
noncomputable def row_computes : PolyComputes row := rowInput_computes.comp (mapWith_computes entry_computes)

@[simp] theorem row_input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) (i : Fin n) :
    row (pairBits (input A S,i.val.bits)) =
      RationalMatrix.rowEncode (fun j => if i ∈ S ∧ j ∈ S then A i j else 0) := by
  simp only [row, rowInput, input, extractPrefix_pairBits, RationalMatrix.encode,
    indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j : Fin n => entry
    (pairBits (pairBits (input A S,i.val.bits),j.val.bits)))) = _
  simp only [entry_input, RationalMatrix.rowEncode_eq]

noncomputable def run (x : Word) : Word :=
  mapWith row (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes row_computes)

@[simp] theorem run_input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) :
    run (input A S) = RationalMatrix.encode
      (fun i j => if i ∈ S ∧ j ∈ S then A i j else 0) := by
  simp only [run, input, extractPrefix_pairBits, RationalMatrix.encode, indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun i : Fin n => row (pairBits (input A S,i.val.bits)))) = _
  simp only [row_input]

@[simp] theorem run_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    run (input (GraphResidualConnectivity.capacity G) S) =
      RationalMatrix.encode (GraphResidualConnectivity.capacity (blockGraph G S)) := by
  rw [run_input]
  congr 1
  funext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : G.Adj i j <;>
    simp only [GraphResidualConnectivity.capacity, blockGraph,hi,hj,ha,ite_true,
      ite_false,and_self,and_false,false_and]

theorem maskCode_length (S : Finset (Fin n)) : (maskCode S).length = 4*n := by
  simp [maskCode, WordList.length_encode,Function.comp_def]
  omega

end UnifiedPSD.BinaryGraphMask
