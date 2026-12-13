import BinaryBookPadded
import BinaryFiniteBool

/-! # Binary access to the rational squared entries of the chosen book pair -/

namespace UnifiedPSD.BinaryBookRecord
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BookDirect RationalPairSelection

attribute [local irreducible] WordList.Lookup.run

def pairIndices : Word → Word := extractPrefix ∘ discardPrefix
def first : Word → Word := extractPrefix ∘ pairIndices
def second : Word → Word := discardPrefix ∘ pairIndices
def fields : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def pairIndices_computes : PolyComputes pairIndices := discardPrefix_computes.comp extractPrefix_computes
noncomputable def first_computes : PolyComputes first := pairIndices_computes.comp extractPrefix_computes
noncomputable def second_computes : PolyComputes second := pairIndices_computes.comp discardPrefix_computes
noncomputable def fields_computes : PolyComputes fields := discardPrefix_computes.comp discardPrefix_computes

noncomputable def field (k : ℕ) (x : Word) : Word := Lookup.run (pairBits (k.bits,fields x))
noncomputable def field_computes (k : ℕ) : PolyComputes (field k) :=
  ((const_computes k.bits).pair fields_computes).comp Lookup.run_computes

theorem first_record {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (i j : Fin m) :
    first (BinaryBookPair.recordCode a b c (i,j)) = i.val.bits := by
  simp only [first,pairIndices,BinaryBookPair.recordCode,BinaryRationalArgmax.code,
    BinaryBookPair.payload,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]
theorem second_record {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (i j : Fin m) :
    second (BinaryBookPair.recordCode a b c (i,j)) = j.val.bits := by
  simp only [second,pairIndices,BinaryBookPair.recordCode,BinaryRationalArgmax.code,
    BinaryBookPair.payload,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]
theorem field_record {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (i j : Fin m) (k : Fin 6) :
    field k.val (BinaryBookPair.recordCode a b c (i,j)) = BinaryRational.encode
      ((BinaryBookPair.fields (PairRationalOracle.pairOracle (a i) (a j) (b i) (b j) c))[k.val]?.getD 0) := by
  simp only [field,fields,BinaryBookPair.recordCode,BinaryRationalArgmax.code,
    BinaryBookPair.payload,Function.comp_apply,discardPrefix_pairBits,RationalArray.encode,
    Lookup.run_encode,BinaryBookPair.fields,List.map_cons,List.map_nil]
  fin_cases k <;> rfl

def paddedIndex (x : Word) : Word := (2+BinaryArithmetic.value (discardPrefix x)).bits
noncomputable def paddedIndex_computes : PolyComputes paddedIndex :=
  NatOps.add (const_computes (2:ℕ).bits) discardPrefix_computes
def atFirst (x : Word) : Bool := wordEq (pairBits (paddedIndex x,first (extractPrefix x)))
def atSecond (x : Word) : Bool := wordEq (pairBits (paddedIndex x,second (extractPrefix x)))
noncomputable def atFirst_computes : PolyComputes (fun x => [atFirst x]) :=
  (paddedIndex_computes.pair (extractPrefix_computes.comp first_computes)).comp wordEq_computes
noncomputable def atSecond_computes : PolyComputes (fun x => [atSecond x]) :=
  (paddedIndex_computes.pair (extractPrefix_computes.comp second_computes)).comp wordEq_computes

noncomputable def leaf (side : Bool) (x : Word) : Word :=
  if atFirst x then field (if side then 2 else 0) (extractPrefix x)
  else if atSecond x then field (if side then 3 else 1) (extractPrefix x)
  else BinaryRational.encode 0
noncomputable def leaf_computes (side : Bool) : PolyComputes (leaf side) :=
  atFirst_computes.cond (extractPrefix_computes.comp (field_computes (if side then 2 else 0)))
    (atSecond_computes.cond (extractPrefix_computes.comp (field_computes (if side then 3 else 1)))
      (const_computes (BinaryRational.encode 0)))

theorem leaf_record {m : ℕ} (side : Bool) (a b : Fin m → ℚ) (c : ℚ)
    (i j : Fin (2+m)) (v : Fin m) :
    leaf side (pairBits (BinaryBookPair.recordCode (pad a) (pad b) c (i,j),v.val.bits)) =
      BinaryRational.encode ((BinaryBookPadded.pairOutput a b c i j).z
        (some (if side then Sum.inr v else Sum.inl v))) := by
  have hbits (x y : ℕ) : x.bits = y.bits ↔ x = y := by
    constructor
    · intro h
      have hh := congrArg BinaryArithmetic.value h
      simpa only [BinaryArithmetic.value_bits] using hh
    · exact congrArg Nat.bits
  have hi : (2+v.val).bits = i.val.bits ↔ Fin.natAdd 2 v = i := by
    rw [hbits,Fin.ext_iff]
    rfl
  have hj : (2+v.val).bits = j.val.bits ↔ Fin.natAdd 2 v = j := by
    rw [hbits,Fin.ext_iff]
    rfl
  have h0 := field_record (pad a) (pad b) c i j ⟨0,by omega⟩
  have h1 := field_record (pad a) (pad b) c i j ⟨1,by omega⟩
  have h2 := field_record (pad a) (pad b) c i j ⟨2,by omega⟩
  have h3 := field_record (pad a) (pad b) c i j ⟨3,by omega⟩
  simp only [BinaryBookPair.fields,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some] at h0 h1 h2 h3
  cases side <;>
    simp only [leaf,atFirst,atSecond,paddedIndex,extractPrefix_pairBits,discardPrefix_pairBits,
      BinaryArithmetic.value_bits,first_record,second_record,wordEq_pair,hi,hj,decide_eq_true_eq,
      Bool.false_eq_true,ite_true,ite_false,BinaryBookPadded.pairOutput,BookDirect.squares,
      RationalDiagonalMaximum.rationalPairLift,h0,h1,h2,h3]
  all_goals split_ifs <;> rfl

theorem coupling_record {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (i j : Fin (2+m)) :
    field 4 (BinaryBookPair.recordCode (pad a) (pad b) c (i,j)) =
      BinaryRational.encode ((BinaryBookPadded.pairOutput a b c i j).z none) := by
  simpa only [BinaryBookPair.fields,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,BinaryBookPadded.pairOutput,BookDirect.squares] using
    field_record (pad a) (pad b) c i j ⟨4,by omega⟩

end UnifiedPSD.BinaryBookRecord
