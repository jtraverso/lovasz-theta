import BinaryRationalExpressions
import BinaryRationalArgmax
import BinaryWordLists
import RationalMaximizingPair

/-! # The complete coordinate-pair optimizer in the shared binary model

The program enumerates the actual input positions, evaluates every ordered
pair with first index smaller than the second, and retains the first maximum
with its full rational payload. This supplies a directly composable
`PolyComputes` book oracle for the global binary driver.
-/

namespace UnifiedPSD.BinaryBookPair

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open PairRationalOracle

abbrev Word := List Bool

attribute [local irreducible] WordList.mapWith WordList.Lookup.run WordList.Indices.run
  BinaryRationalExpressions.pairProgram BinaryWordLists.flatMapWith BinaryRationalArgmax.run

def input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : Word :=
  pairBits (RationalMatrix.rowEncode a,pairBits (RationalMatrix.rowEncode b,BinaryRational.encode c))

theorem input_first {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    extractPrefix (input a b c) = RationalMatrix.rowEncode a := by
  rw [input,extractPrefix_pairBits]

theorem input_indices {n : ℕ} (a : Fin n → ℚ) :
    Indices.run (RationalMatrix.rowEncode a) =
      encode ((List.finRange n).map (fun i => i.val.bits)) := by
  rw [RationalMatrix.rowEncode_eq,indices_ofFn,List.ofFn_eq_map]

def firstVector : Word → Word := extractPrefix ∘ extractPrefix
def secondVector : Word → Word := extractPrefix ∘ discardPrefix ∘ extractPrefix
def couplingWord : Word → Word := discardPrefix ∘ discardPrefix ∘ extractPrefix
def firstIndex : Word → Word := extractPrefix ∘ discardPrefix
def secondIndex : Word → Word := discardPrefix ∘ discardPrefix

noncomputable def firstVector_computes : PolyComputes firstVector :=
  extractPrefix_computes.comp extractPrefix_computes
noncomputable def secondVector_computes : PolyComputes secondVector :=
  (extractPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def couplingWord_computes : PolyComputes couplingWord :=
  (extractPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def firstIndex_computes : PolyComputes firstIndex :=
  discardPrefix_computes.comp extractPrefix_computes
noncomputable def secondIndex_computes : PolyComputes secondIndex :=
  discardPrefix_computes.comp discardPrefix_computes

noncomputable def entry (v i : Word → Word) (x : Word) : Word :=
  Lookup.run (pairBits (i x,v x))
noncomputable def entry_computes {v i : Word → Word}
    (hv : PolyComputes v) (hi : PolyComputes i) : PolyComputes (entry v i) :=
  (hi.pair hv).comp Lookup.run_computes

noncomputable def environmentWord (x : Word) : Word :=
  cons (entry firstVector firstIndex x)
    (cons (entry firstVector secondIndex x)
      (cons (entry secondVector firstIndex x)
        (cons (entry secondVector secondIndex x) (cons (couplingWord x) []))))

noncomputable def environmentWord_computes : PolyComputes environmentWord :=
  cons_computes (entry_computes firstVector_computes firstIndex_computes)
    (cons_computes (entry_computes firstVector_computes secondIndex_computes)
      (cons_computes (entry_computes secondVector_computes firstIndex_computes)
        (cons_computes (entry_computes secondVector_computes secondIndex_computes)
          (cons_computes couplingWord_computes (const_computes [])))))

theorem environmentWord_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i j : Fin n) :
    environmentWord (pairBits (input a b c,pairBits (i.val.bits,j.val.bits))) =
      BinaryRationalExpressions.environmentCode ![a i,a j,b i,b j,c] := by
  simp only [environmentWord,entry,firstVector,secondVector,couplingWord,firstIndex,
    secondIndex,Function.comp_apply,input,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.rowEncode_eq,lookup_ofFn]
  rfl

noncomputable def pairWord : Word → Word := BinaryRationalExpressions.pairProgram ∘ environmentWord
noncomputable def pairWord_computes : PolyComputes pairWord :=
  environmentWord_computes.comp BinaryRationalExpressions.pairProgram_computes

def fields (p : PairData) : List ℚ := [p.u₁sq,p.u₂sq,p.v₁sq,p.v₂sq,p.dotsq,p.value]

theorem pairWord_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i j : Fin n) :
    pairWord (pairBits (input a b c,pairBits (i.val.bits,j.val.bits))) =
      RationalArray.encode (fields (pairOracle (a i) (a j) (b i) (b j) c)) := by
  rw [pairWord,Function.comp_apply,environmentWord_input,BinaryRationalExpressions.pairProgram_spec]
  rfl

noncomputable def valueWord (x : Word) : Word := Lookup.run (pairBits ((5:ℕ).bits,pairWord x))
noncomputable def valueWord_computes : PolyComputes valueWord :=
  ((const_computes (5:ℕ).bits).pair pairWord_computes).comp Lookup.run_computes

theorem valueWord_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i j : Fin n) :
    valueWord (pairBits (input a b c,pairBits (i.val.bits,j.val.bits))) =
      BinaryRational.encode (pairOracle (a i) (a j) (b i) (b j) c).value := by
  rw [valueWord,pairWord_input]
  simp only [RationalArray.encode,fields,List.map_cons,List.map_nil,Lookup.run_encode]
  rfl

noncomputable def record (x : Word) : Word :=
  pairBits (valueWord x,pairBits (discardPrefix x,pairWord x))
noncomputable def record_computes : PolyComputes record :=
  valueWord_computes.pair (discardPrefix_computes.pair pairWord_computes)

def value {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (p : Fin n × Fin n) : ℚ :=
  (pairOracle (a p.1) (a p.2) (b p.1) (b p.2) c).value
def payload {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (p : Fin n × Fin n) : Word :=
  pairBits (pairBits (p.1.val.bits,p.2.val.bits),
    RationalArray.encode (fields (pairOracle (a p.1) (a p.2) (b p.1) (b p.2) c)))
def recordCode {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : Fin n × Fin n → Word :=
  BinaryRationalArgmax.code (value a b c) (payload a b c)

theorem record_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i j : Fin n) :
    record (pairBits (input a b c,pairBits (i.val.bits,j.val.bits))) = recordCode a b c (i,j) := by
  rw [record,valueWord_input,pairWord_input,discardPrefix_pairBits]
  rfl

noncomputable def singletonRecord (x : Word) : Word :=
  if BinaryArithmetic.value (discardPrefix (discardPrefix x)) ≤
      BinaryArithmetic.value (extractPrefix (discardPrefix x)) then []
  else cons (record x) []

noncomputable def singletonRecord_computes : PolyComputes singletonRecord := by
  have h := (NatOps.le secondIndex_computes firstIndex_computes).cond (const_computes [])
    (cons_computes record_computes (const_computes []))
  convert h using 1
  funext x
  simp only [singletonRecord,firstIndex,secondIndex,Function.comp_apply]
  by_cases hle : BinaryArithmetic.value (discardPrefix (discardPrefix x)) ≤
      BinaryArithmetic.value (extractPrefix (discardPrefix x))
  · simp [hle]
  · simp [hle]

theorem singletonRecord_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i j : Fin n) :
    singletonRecord (pairBits (input a b c,pairBits (i.val.bits,j.val.bits))) =
      encode ((if i < j then [(i,j)] else []).map (recordCode a b c)) := by
  simp only [singletonRecord,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,record_input]
  by_cases h : i < j
  · simp [h,show ¬j.val ≤ i.val from not_le.mpr h,encode]
  · simp [h,show j.val ≤ i.val from le_of_not_gt h,encode]

noncomputable def rowItem (x : Word) : Word :=
  singletonRecord (pairBits (extractPrefix (extractPrefix x),
    pairBits (discardPrefix (extractPrefix x),discardPrefix x)))
noncomputable def rowItem_computes : PolyComputes rowItem :=
  ((extractPrefix_computes.comp extractPrefix_computes).pair
    ((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes)).comp
      singletonRecord_computes

noncomputable def row (x : Word) : Word :=
  BinaryWordLists.flatMapWith rowItem
    (pairBits (x,Indices.run (extractPrefix (extractPrefix x))))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp
    Indices.run_computes)).comp (BinaryWordLists.flatMapWith_computes rowItem_computes)

def rowPairs {n : ℕ} (i : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun j => if i < j then [(i,j)] else [])
def pairs (n : ℕ) : List (Fin n × Fin n) := (List.finRange n).flatMap rowPairs

theorem row_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (i : Fin n) :
    row (pairBits (input a b c,i.val.bits)) =
      encode ((rowPairs i).map (recordCode a b c)) := by
  unfold row
  simp only [extractPrefix_pairBits,input_first,input_indices]
  apply BinaryWordLists.flatMapWith_map
  intro j _
  simp only [rowItem,extractPrefix_pairBits,discardPrefix_pairBits]
  exact singletonRecord_input a b c i j

noncomputable def table (x : Word) : Word :=
  BinaryWordLists.flatMapWith row (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def table_computes : PolyComputes table :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (BinaryWordLists.flatMapWith_computes row_computes)

theorem table_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    table (input a b c) = encode ((pairs n).map (recordCode a b c)) := by
  unfold table
  rw [input_first,input_indices]
  apply BinaryWordLists.flatMapWith_map
  intro i _
  exact row_input a b c i

noncomputable def run : Word → Word := BinaryRationalArgmax.run ∘ table
noncomputable def run_computes : PolyComputes run := table_computes.comp BinaryRationalArgmax.run_computes

theorem run_input {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    run (input a b c) = BinaryRationalArgmax.optionCode
      (value a b c) (payload a b c) ((pairs n).argmax (value a b c)) := by
  rw [run,Function.comp_apply,table_input]
  exact BinaryRationalArgmax.run_code _ _ _

theorem mem_pairs {n : ℕ} (p : Fin n × Fin n) : p ∈ pairs n ↔ p.1 < p.2 := by
  rcases p with ⟨i,j⟩
  simp [pairs,rowPairs]

theorem run_attains {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (hn : 2 ≤ n) :
    ∃ i j : Fin n, i < j ∧ run (input a b c) = recordCode a b c (i,j) ∧
      ∀ k l : Fin n,k < l → value a b c (k,l) ≤ value a b c (i,j) := by
  have hne : pairs n ≠ [] := by
    have hm : ((⟨0,by omega⟩ : Fin n),⟨1,by omega⟩) ∈ pairs n := (mem_pairs _).mpr (by change 0 < 1; decide)
    intro he
    simp [he] at hm
  cases h : (pairs n).argmax (value a b c) with
  | none => exact False.elim (hne (List.argmax_eq_none.mp h))
  | some p =>
    refine ⟨p.1,p.2,(mem_pairs _).mp (List.argmax_mem h),?_,?_⟩
    · simp only [run_input,h,BinaryRationalArgmax.optionCode,recordCode]
    · intro k l hkl
      exact List.le_of_mem_argmax ((mem_pairs _).mpr hkl) h

theorem run_realized {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (hn : 2 ≤ n) :
    ∃ i j : Fin n,∃ w : RationalDiagonalMaximum.RationalMaximum a b c,
      i < j ∧ run (input a b c) = recordCode a b c (i,j) ∧
      w.uSquares = RationalDiagonalMaximum.rationalPairLift i j
        (pairOracle (a i) (a j) (b i) (b j) c).u₁sq
        (pairOracle (a i) (a j) (b i) (b j) c).u₂sq ∧
      w.vSquares = RationalDiagonalMaximum.rationalPairLift i j
        (pairOracle (a i) (a j) (b i) (b j) c).v₁sq
        (pairOracle (a i) (a j) (b i) (b j) c).v₂sq ∧
      w.couplingSquare = (pairOracle (a i) (a j) (b i) (b j) c).dotsq ∧
      w.value = (pairOracle (a i) (a j) (b i) (b j) c).value := by
  obtain ⟨i,j,hij,hcode,hmax⟩ := run_attains a b c hn
  obtain ⟨w,hu,hv,hd,hw⟩ := RationalMaximizingPair.pair_realized_of_dominating
    a b c hn i j hij hmax
  exact ⟨i,j,w,hij,hcode,hu,hv,hd,hw⟩

end UnifiedPSD.BinaryBookPair
