import BinaryContextMaximum
import OAI.Combinatorics.KMedianRecovery.Encoding.Words
import Mathlib.Data.List.MinMax

/-! # A binary rational argmax retaining the first maximizer

Each nonempty record is `(rational score, payload)`; the empty word denotes
absence. The output is one complete original record, so every payload field
stays synchronized with the selected value.
-/

namespace UnifiedPSD.BinaryRationalArgmax

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool

def score (record : Word) : ℚ := BinaryRational.decode (extractPrefix record)

def select (x : Word) : Word :=
  if extractPrefix x = [] then discardPrefix x
  else if discardPrefix x = [] then extractPrefix x
  else if score (discardPrefix x) ≤ score (extractPrefix x) then extractPrefix x
  else discardPrefix x

noncomputable def select_computes : PolyComputes select := by
  have hf := extractPrefix_computes
  have hs := discardPrefix_computes
  have hc : PolyComputes (fun x => [decide (score (discardPrefix x) ≤
      score (extractPrefix x))]) := by
    have h := ((RatOps.ofWords (hs.comp extractPrefix_computes)).pair
      (RatOps.ofWords (hf.comp extractPrefix_computes))).comp BinaryRational.leWords_computes
    convert h using 1
    funext x
    simp only [score,Function.comp_apply,BinaryRational.leWords_pair]
    rfl
  have h := (hf.comp isEmpty_computes).cond hs
    ((hs.comp isEmpty_computes).cond hf (hc.cond hf hs))
  change PolyComputes (fun x => if extractPrefix x = [] then discardPrefix x
    else if discardPrefix x = [] then extractPrefix x
    else if score (discardPrefix x) ≤ score (extractPrefix x) then extractPrefix x
    else discardPrefix x)
  simpa only [decide_eq_true_eq] using h

theorem select_length (a b : Word) :
    (select (pairBits (a,b))).length ≤ max a.length b.length := by
  simp only [select,extractPrefix_pairBits,discardPrefix_pairBits]
  split_ifs <;> first | exact le_max_left _ _ | exact le_max_right _ _

def code {α : Type*} (value : α → ℚ) (payload : α → Word) (a : α) : Word :=
  pairBits (BinaryRational.encode (value a),payload a)

def optionCode {α : Type*} (value : α → ℚ) (payload : α → Word) : Option α → Word
  | none => []
  | some a => code value payload a

theorem code_ne_nil {α : Type*} (value : α → ℚ) (payload : α → Word) (a : α) :
    code value payload a ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [code,pairBits_length,List.length_nil] at hl
  omega

@[simp] theorem score_code {α : Type*} (value : α → ℚ) (payload : α → Word) (a : α) :
    score (code value payload a) = value a := by
  simp only [score,code,extractPrefix_pairBits,BinaryRational.decode_encode]

theorem select_code {α : Type*} (value : α → ℚ) (payload : α → Word)
    (a : Option α) (b : α) :
    select (pairBits (optionCode value payload a,code value payload b)) =
      optionCode value payload (List.argAux (fun b c => value c < value b) a b) := by
  cases a with
  | none => simp [select,optionCode,List.argAux]
  | some a =>
    simp only [select,optionCode,extractPrefix_pairBits,discardPrefix_pairBits,
      code_ne_nil,ite_false,score_code,List.argAux]
    by_cases h : value a < value b
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]

theorem fold_code {α : Type*} (value : α → ℚ) (payload : α → Word)
    (xs : List α) (a : Option α) (ctx : Word) :
    (xs.map (code value payload)).foldl
        (Fold.operation (BinaryContextMaximum.operation discardPrefix select) ctx)
        (optionCode value payload a) =
      optionCode value payload (xs.foldl (List.argAux (fun b c => value c < value b)) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons,List.foldl_cons,BinaryContextMaximum.operation_pack,
      discardPrefix_pairBits,select_code]
    exact ih _

noncomputable def run (x : Word) : Word :=
  BinaryContextMaximum.run discardPrefix_computes select (Fold.pack x [] [])

noncomputable def run_computes : PolyComputes run :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (BinaryContextMaximum.run_computes discardPrefix_computes select_computes)

theorem run_code {α : Type*} (value : α → ℚ) (payload : α → Word) (xs : List α) :
    run (encode (xs.map (code value payload))) =
      optionCode value payload (xs.argmax value) := by
  rw [run,BinaryContextMaximum.run_spec _ select_length]
  exact fold_code value payload xs none []

theorem run_code_min {α : Type*} (value : α → ℕ) (payload : α → Word) (xs : List α) :
    run (encode (xs.map (code (fun a => -(value a : ℚ)) payload))) =
      optionCode (fun a => -(value a : ℚ)) payload (xs.argmin value) := by
  rw [run_code]
  have hc : List.argAux (fun b c : α => -(value c : ℚ) < -(value b : ℚ)) =
      List.argAux (fun b c : α => value b < value c) := by
    funext o b
    cases o with
    | none => rfl
    | some a => simp only [List.argAux,neg_lt_neg_iff,Nat.cast_lt]
  exact congrArg (optionCode (fun a => -(value a : ℚ)) payload)
    (congrArg (fun f => xs.foldl f none) hc)

end UnifiedPSD.BinaryRationalArgmax
