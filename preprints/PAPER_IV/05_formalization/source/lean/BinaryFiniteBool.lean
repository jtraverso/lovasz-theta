import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Binary-machine closure for finite Boolean scans and exact words

These combinators are total on arbitrary bit strings. Their contracts on
encoded finite lists provide polynomial loops without enumerating subsets.
-/

namespace UnifiedPSD.BinaryFiniteBool

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool

noncomputable def not_computes {p : Word → Bool}
    (hp : PolyComputes (fun x => [p x])) : PolyComputes (fun x => [!p x]) := by
  convert hp.cond (const_computes [false]) (const_computes [true]) using 1
  funext x
  cases p x <;> rfl

noncomputable def and_computes {p q : Word → Bool}
    (hp : PolyComputes (fun x => [p x])) (hq : PolyComputes (fun x => [q x])) :
    PolyComputes (fun x => [p x && q x]) := by
  convert hp.cond hq (const_computes [false]) using 1
  funext x
  cases p x <;> rfl

noncomputable def or_computes {p q : Word → Bool}
    (hp : PolyComputes (fun x => [p x])) (hq : PolyComputes (fun x => [q x])) :
    PolyComputes (fun x => [p x || q x]) := by
  convert hp.cond (const_computes [true]) hq using 1
  funext x
  cases p x <;> rfl

def decodeBit (x : Word) : Bool := decide (1 ≤ value x)
noncomputable def decodeBit_computes : PolyComputes (fun x => [decodeBit x]) := by
  convert NatOps.le (const_computes [true]) id_computes using 1
  funext x
  simp only [decodeBit,value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,id_eq]
  congr 1

@[simp] theorem decodeBit_single (b : Bool) : decodeBit [b] = b := by
  cases b <;> rfl

noncomputable def readBit_computes {f : Word → Word} (hf : PolyComputes f) :
    PolyComputes (fun x => [decodeBit (f x)]) := hf.comp decodeBit_computes

def wordEq (x : Word) : Bool :=
  decide (value (extractPrefix x ++ [true]) ≤ value (discardPrefix x ++ [true])) &&
  decide (value (discardPrefix x ++ [true]) ≤ value (extractPrefix x ++ [true]))

noncomputable def wordEq_computes : PolyComputes (fun x => [wordEq x]) := by
  let hl := extractPrefix_computes.append (const_computes [true])
  let hr := discardPrefix_computes.append (const_computes [true])
  exact and_computes (NatOps.le hl hr) (NatOps.le hr hl)

@[simp] theorem wordEq_pair (a b : Word) : wordEq (pairBits (a,b)) = decide (a = b) := by
  have he : value (a ++ [true]) = value (b ++ [true]) ↔ a = b := by
    constructor
    · intro h
      have hh := congrArg Nat.bits h
      simp only [bits_value_append_true] at hh
      exact (List.append_left_inj [true]).mp hh
    · rintro rfl
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [wordEq, extractPrefix_pairBits, discardPrefix_pairBits, Bool.and_eq_true,
    decide_eq_true_eq, ← le_antisymm_iff, he]

noncomputable def any (p : Word → Bool) (x : Word) : Bool :=
  decide (Find.run p x ≠ [])
noncomputable def any_computes {p : Word → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [any p x]) := by
  have h := not_computes ((Find.run_computes hp).comp isEmpty_computes)
  simpa only [any, ← decide_not] using h

theorem any_encode (p : Word → Bool) (ctx : Word) (ws : List Word) :
    any p (pairBits (ctx,WordList.encode ws)) =
      ws.any (fun w => p (pairBits (ctx,w))) := by
  simp only [any, Find.run_encode]
  rw [← List.isSome_find?]
  cases ws.find? (fun w => p (pairBits (ctx,w))) <;> simp [Find.optionEncode]

noncomputable def all (p : Word → Bool) (x : Word) : Bool := !(any (fun y => !p y) x)
noncomputable def all_computes {p : Word → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (fun x => [all p x]) :=
  not_computes (any_computes (not_computes hp))

theorem all_encode (p : Word → Bool) (ctx : Word) (ws : List Word) :
    all p (pairBits (ctx,WordList.encode ws)) =
      ws.all (fun w => p (pairBits (ctx,w))) := by
  rw [all, any_encode]
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]

end UnifiedPSD.BinaryFiniteBool
