import BinaryMinCut
import BinaryCutCapacity
import BinaryRationalArgmax
import BinaryWordLists
import BinaryTerminalMincut

/-! # Exact binary terminal-cut enumeration and selection

At most n squared source/sink pairs are generated from the encoded matrix.
Each eligible pair calls the complete min-cut machine, and the first minimum
is selected by the shared rational argmax machine with negated capacities.
-/

namespace UnifiedPSD.BinaryTerminalCutMachine

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryGraphMask (maskCode member member_computes)
open BinaryFiniteBool (and_computes not_computes wordEq wordEq_computes)

abbrev Word := List Bool

attribute [local irreducible] WordList.Indices.run WordList.mapWith BinaryWordLists.flatMapWith
  BinaryMinCut.run BinaryCutCapacity.run BinaryRationalArgmax.run

variable {n : ℕ}

def input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) : Word :=
  pairBits (RationalMatrix.encode (fun i j => (c i j : ℚ)), maskCode U)

theorem input_first (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    extractPrefix (input c U) = RationalMatrix.encode (fun i j => (c i j : ℚ)) := by
  simp only [input, extractPrefix_pairBits]
theorem input_indices (c : Fin n → Fin n → ℕ) :
    Indices.run (RationalMatrix.encode (fun i j => (c i j : ℚ))) =
      encode ((List.finRange n).map (fun i => i.val.bits)) := by
  change Indices.run (WordList.encode (List.ofFn (fun i : Fin n =>
    RationalMatrix.rowEncode (fun j => (c i j : ℚ))))) = _
  rw [indices_ofFn, List.ofFn_eq_map]

-- Candidate context: pair(original input, pair(source index, sink index)).
def matrixWord : Word → Word := extractPrefix ∘ extractPrefix
def terminals : Word → Word := discardPrefix ∘ extractPrefix
def firstIndex : Word → Word := extractPrefix ∘ discardPrefix
def secondIndex : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def matrixWord_computes : PolyComputes matrixWord := extractPrefix_computes.comp extractPrefix_computes
noncomputable def terminals_computes : PolyComputes terminals := extractPrefix_computes.comp discardPrefix_computes
noncomputable def firstIndex_computes : PolyComputes firstIndex := discardPrefix_computes.comp extractPrefix_computes
noncomputable def secondIndex_computes : PolyComputes secondIndex := discardPrefix_computes.comp discardPrefix_computes

noncomputable def eligible (x : Word) : Bool :=
  member (pairBits (terminals x, firstIndex x)) &&
    (member (pairBits (terminals x, secondIndex x)) &&
      !wordEq (pairBits (firstIndex x, secondIndex x)))
noncomputable def eligible_computes : PolyComputes (fun x => [eligible x]) :=
  and_computes ((terminals_computes.pair firstIndex_computes).comp member_computes)
    (and_computes ((terminals_computes.pair secondIndex_computes).comp member_computes)
      (not_computes ((firstIndex_computes.pair secondIndex_computes).comp wordEq_computes)))

noncomputable def cut (x : Word) : Word :=
  BinaryMinCut.run (pairBits (firstIndex x, pairBits (secondIndex x, matrixWord x)))
noncomputable def cut_computes : PolyComputes cut :=
  (firstIndex_computes.pair (secondIndex_computes.pair matrixWord_computes)).comp BinaryMinCut.run_computes

noncomputable def cutValue (x : Word) : Word := BinaryCutCapacity.run (pairBits (cut x, matrixWord x))
noncomputable def cutValue_computes : PolyComputes cutValue :=
  (cut_computes.pair matrixWord_computes).comp BinaryCutCapacity.run_computes
noncomputable def record (x : Word) : Word :=
  pairBits (BinaryRational.encode (-BinaryRational.decode (cutValue x)), cut x)
noncomputable def record_computes : PolyComputes record :=
  (RatOps.neg (RatOps.ofWords cutValue_computes)).pair cut_computes

def recordCode (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : Word :=
  BinaryRationalArgmax.code (fun S => -(UnitFlow.cutCapacity c S : ℚ)) maskCode S

theorem cut_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a z : Fin n) :
    cut (pairBits (input c U, pairBits (a.val.bits, z.val.bits))) =
      maskCode (BinaryCapacityScaling.minCut c a z) := by
  unfold cut
  simp only [firstIndex, secondIndex, matrixWord, Function.comp_apply, input,
    extractPrefix_pairBits, discardPrefix_pairBits]
  exact BinaryMinCut.run_input c a z

theorem record_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a z : Fin n) :
    record (pairBits (input c U, pairBits (a.val.bits, z.val.bits))) =
      recordCode c (BinaryCapacityScaling.minCut c a z) := by
  unfold record cutValue
  rw [cut_input]
  simp only [matrixWord, Function.comp_apply, extractPrefix_pairBits, input_first]
  have h := BinaryCutCapacity.run_nat c (BinaryCapacityScaling.minCut c a z)
  change BinaryCutCapacity.run (pairBits (maskCode (BinaryCapacityScaling.minCut c a z),
    RationalMatrix.encode (fun i j => (c i j : ℚ)))) = _ at h
  rw [h, BinaryRational.decode_encode]
  rfl

theorem eligible_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a z : Fin n) :
    eligible (pairBits (input c U, pairBits (a.val.bits, z.val.bits))) =
      decide (a ∈ U ∧ z ∈ U ∧ a ≠ z) := by
  simp only [eligible, terminals, firstIndex, secondIndex, Function.comp_apply, input,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMask.member_maskCode,
    BinaryFiniteBool.wordEq_pair, BinaryGraphMask.bits_eq_iff,
    ← decide_not, ← Bool.decide_and]

noncomputable def singletonRecord (x : Word) : Word := if eligible x then cons (record x) [] else []
noncomputable def singletonRecord_computes : PolyComputes singletonRecord :=
  eligible_computes.cond (cons_computes record_computes (const_computes [])) (const_computes [])

theorem singletonRecord_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a z : Fin n) :
    singletonRecord (pairBits (input c U, pairBits (a.val.bits, z.val.bits))) =
      encode ((if a ∈ U ∧ z ∈ U ∧ a ≠ z then [BinaryCapacityScaling.minCut c a z] else []).map (recordCode c)) := by
  rw [singletonRecord, eligible_input]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp only [record_input, List.map_cons, List.map_nil, encode]

attribute [local irreducible] singletonRecord

noncomputable def rowItem (x : Word) : Word := singletonRecord
  (pairBits (extractPrefix (extractPrefix x), pairBits (discardPrefix (extractPrefix x), discardPrefix x)))
noncomputable def rowItem_computes : PolyComputes rowItem :=
  ((extractPrefix_computes.comp extractPrefix_computes).pair
    ((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes)).comp singletonRecord_computes
noncomputable def row (x : Word) : Word :=
  BinaryWordLists.flatMapWith rowItem (pairBits (x, Indices.run (extractPrefix (extractPrefix x))))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp Indices.run_computes)).comp
    (BinaryWordLists.flatMapWith_computes rowItem_computes)

def rowCuts (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a : Fin n) : List (Finset (Fin n)) :=
  (List.finRange n).flatMap (fun z => if a ∈ U ∧ z ∈ U ∧ a ≠ z then [BinaryCapacityScaling.minCut c a z] else [])
def cuts (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) : List (Finset (Fin n)) :=
  (List.finRange n).flatMap (rowCuts c U)

theorem row_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a : Fin n) :
    row (pairBits (input c U, a.val.bits)) = encode ((rowCuts c U a).map (recordCode c)) := by
  unfold row
  simp only [extractPrefix_pairBits, input_first, input_indices]
  apply BinaryWordLists.flatMapWith_map
  intro z _
  simp only [rowItem, extractPrefix_pairBits, discardPrefix_pairBits]
  exact singletonRecord_input c U a z

noncomputable def table (x : Word) : Word :=
  BinaryWordLists.flatMapWith row (pairBits (x, Indices.run (extractPrefix x)))
noncomputable def table_computes : PolyComputes table :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (BinaryWordLists.flatMapWith_computes row_computes)

theorem table_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    table (input c U) = encode ((cuts c U).map (recordCode c)) := by
  unfold table
  rw [input_first, input_indices]
  apply BinaryWordLists.flatMapWith_map
  intro a _
  exact row_input c U a

private theorem filter_map_product {α β γ : Type} (xs : List α) (ys : List β)
    (p : α × β → Bool) (f : α × β → γ) :
    (((xs.product ys).filter p).map f) =
      xs.flatMap (fun a => ys.flatMap (fun b => if p (a,b) then [f (a,b)] else [])) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      change (((ys.map (fun b => (a,b)) ++ xs.product ys).filter p).map f) = _
      rw [List.filter_append, List.map_append, List.flatMap_cons, ih]
      congr 1
      clear ih
      induction ys with
      | nil => simp
      | cons b ys ihy =>
          cases hp : p (a,b) <;> simp [hp, ihy]

theorem cuts_eq (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    cuts c U = BinaryTerminalMincut.pairCuts c U := by
  rw [BinaryTerminalMincut.pairCuts, filter_map_product]
  unfold cuts rowCuts
  simp only [decide_eq_true_eq, BinaryTerminalMincut.mincut]

noncomputable def selected : Word → Word := BinaryRationalArgmax.run ∘ table
noncomputable def selected_computes : PolyComputes selected := table_computes.comp BinaryRationalArgmax.run_computes

theorem selected_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    selected (input c U) = BinaryRationalArgmax.optionCode
      (fun S => -(UnitFlow.cutCapacity c S : ℚ)) maskCode
      ((BinaryTerminalMincut.pairCuts c U).argmin (UnitFlow.cutCapacity c)) := by
  rw [selected, Function.comp_apply, table_input, cuts_eq]
  exact BinaryRationalArgmax.run_code_min _ _ _

noncomputable def emptyMask (x : Word) : Word :=
  mapWith (fun _ => [false]) (pairBits ([], Indices.run (extractPrefix x)))
noncomputable def emptyMask_computes : PolyComputes emptyMask :=
  ((const_computes []).pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes (const_computes [false]))

theorem emptyMask_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    emptyMask (input c U) = maskCode (∅ : Finset (Fin n)) := by
  simp only [emptyMask, input_first, RationalMatrix.encode, indices_ofFn, mapWith_ofFn, maskCode]
  simp

noncomputable def run (x : Word) : Word :=
  if selected x = [] then emptyMask x else discardPrefix (selected x)
noncomputable def run_computes : PolyComputes run := by
  have h := (selected_computes.comp isEmpty_computes).cond emptyMask_computes
    (selected_computes.comp discardPrefix_computes)
  unfold run
  simpa only [Function.comp_def, decide_eq_true_eq] using h

theorem run_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    run (input c U) = maskCode (BinaryTerminalMincut.terminalCut c U) := by
  rw [run, selected_input]
  cases h : (BinaryTerminalMincut.pairCuts c U).argmin (UnitFlow.cutCapacity c) with
  | none => simp [BinaryRationalArgmax.optionCode, emptyMask_input, BinaryTerminalMincut.terminalCut, h]
  | some S =>
      rw [BinaryRationalArgmax.optionCode, ite_eq_right (BinaryRationalArgmax.code_ne_nil _ _ S)]
      simp only [BinaryRationalArgmax.code, discardPrefix_pairBits, BinaryTerminalMincut.terminalCut, h, Option.getD_some]

end UnifiedPSD.BinaryTerminalCutMachine
