import OAI.Combinatorics.KMedianRecovery.Encoding.Words
import OAI.Computability.MatchingCount.UnitFlow

/-! # Polynomial binary machine for the signed flow of a listed path

The machine zips a path with its tail, computes each signed arc contribution,
and uses the verified rational-list summation machine. Arbitrary paths are
accepted; no simplicity or fixed numeric dimension is assumed here.
-/

namespace UnifiedPSD.BinaryPathFlow
open OAI.MetricKMedianRecovery
open OAI.BinaryMatching OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool

private noncomputable def equal_computes {f g : Word → Word}
    (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x => [decide (value (f x) = value (g x))]) := by
  have hh := (NatOps.le hf hg).cond
    ((NatOps.le hg hf).cond (const_computes [true]) (const_computes [false]))
    (const_computes [false])
  convert hh using 1
  funext x
  simp only [decide_eq_true_eq]
  by_cases hfg : value (f x) ≤ value (g x)
  · by_cases hgf : value (g x) ≤ value (f x)
    · simp [Nat.le_antisymm hfg hgf]
    · have hne : value (f x) ≠ value (g x) := fun he => hgf (by omega)
      simp [hfg,hgf,hne]
  · have hne : value (f x) ≠ value (g x) := fun he => hfg (by omega)
    simp [hfg,hne]

def queryFirst : Word → Word := extractPrefix ∘ extractPrefix
def querySecond : Word → Word := discardPrefix ∘ extractPrefix
def pathFirst : Word → Word := extractPrefix ∘ discardPrefix
def pathSecond : Word → Word := discardPrefix ∘ discardPrefix

noncomputable def queryFirst_computes : PolyComputes queryFirst :=
  extractPrefix_computes.comp extractPrefix_computes
noncomputable def querySecond_computes : PolyComputes querySecond :=
  extractPrefix_computes.comp discardPrefix_computes
noncomputable def pathFirst_computes : PolyComputes pathFirst :=
  discardPrefix_computes.comp extractPrefix_computes
noncomputable def pathSecond_computes : PolyComputes pathSecond :=
  discardPrefix_computes.comp discardPrefix_computes

def forward (x : Word) : ℚ :=
  if value (queryFirst x) = value (pathSecond x) ∧
    value (querySecond x) = value (pathFirst x) then 1 else 0

def backward (x : Word) : ℚ :=
  if value (queryFirst x) = value (pathFirst x) ∧
    value (querySecond x) = value (pathSecond x) then 1 else 0

noncomputable def forward_computes : PolyComputes (fun x => BinaryRational.encode (forward x)) := by
  have hh := (equal_computes queryFirst_computes pathSecond_computes).cond
    ((equal_computes querySecond_computes pathFirst_computes).cond (RatOps.const 1) (RatOps.const 0))
    (RatOps.const 0)
  simpa only [forward,ite_and,decide_eq_true_eq,apply_ite] using hh

noncomputable def backward_computes : PolyComputes (fun x => BinaryRational.encode (backward x)) := by
  have hh := (equal_computes queryFirst_computes pathFirst_computes).cond
    ((equal_computes querySecond_computes pathSecond_computes).cond (RatOps.const 1) (RatOps.const 0))
    (RatOps.const 0)
  simpa only [backward,ite_and,decide_eq_true_eq,apply_ite] using hh

def arcOp (x : Word) : Word := BinaryRational.encode (forward x-backward x)

noncomputable def arcOp_computes : PolyComputes arcOp :=
  RatOps.sub forward_computes backward_computes

def natArc (i j : ℕ) (vu : ℕ × ℕ) : ℚ :=
  (((if i=vu.2 ∧ j=vu.1 then (1 : ℤ) else 0)-
    (if i=vu.1 ∧ j=vu.2 then (1 : ℤ) else 0) : ℤ) : ℚ)

theorem arcOp_encode (i j v u : ℕ) :
    arcOp (pairBits (pairBits (i.bits,j.bits),pairBits (v.bits,u.bits))) =
      BinaryRational.encode (natArc i j (v,u)) := by
  simp [arcOp,forward,backward,queryFirst,querySecond,pathFirst,pathSecond,natArc,value_bits]

def natInput (p : List ℕ) (i j : ℕ) : Word :=
  pairBits (pairBits (i.bits,j.bits),WordList.encode (p.map Nat.bits))

noncomputable def pairs (x : Word) : Word :=
  Zip.run (pairBits (discardPrefix x,WordList.tail (discardPrefix x)))

noncomputable def pairs_computes : PolyComputes pairs :=
  (discardPrefix_computes.pair (discardPrefix_computes.comp WordList.tail_computes)).comp
    Zip.run_computes

theorem pairs_input (p : List ℕ) (i j : ℕ) :
    pairs (natInput p i j) = WordList.encode
      ((p.zip p.tail).map (fun vu => pairBits (vu.1.bits,vu.2.bits))) := by
  simp only [pairs,natInput,discardPrefix_pairBits,WordList.tail_encode,
    ← List.map_tail,Zip.run_encode,List.zip_map,List.map_map,Function.comp_def,Prod.map]

attribute [local irreducible] arcOp pairs WordList.mapWith WordList.Zip.run

noncomputable def terms (x : Word) : Word :=
  mapWith arcOp (pairBits (extractPrefix x,pairs x))

noncomputable def terms_computes : PolyComputes terms := by
  have h := PolyComputes.comp
    (f := fun x => pairBits (extractPrefix x,pairs x)) (g := mapWith arcOp)
    (extractPrefix_computes.pair pairs_computes) (mapWith_computes arcOp_computes)
  exact h

theorem terms_input (p : List ℕ) (i j : ℕ) :
    terms (natInput p i j) = RationalArray.encode ((p.zip p.tail).map (natArc i j)) := by
  unfold terms
  rw [pairs_input]
  simp only [natInput,extractPrefix_pairBits,mapWith_encode,
    List.map_map,Function.comp_def,arcOp_encode,RationalArray.encode]

noncomputable def run : Word → Word := RationalArray.sumWords ∘ terms

noncomputable def run_computes : PolyComputes run :=
  terms_computes.comp RationalArray.sumWords_computes

def natFlow (p : List ℕ) (i j : ℕ) : ℤ :=
  ((p.zip p.tail).map (fun vu =>
    (if i=vu.2 ∧ j=vu.1 then 1 else 0)-(if i=vu.1 ∧ j=vu.2 then 1 else 0))).sum

theorem natFlow_fin {n : ℕ} (p : List (Fin n)) (i j : Fin n) :
    natFlow (p.map Fin.val) i.val j.val = UnitFlow.pathFlow p i j := by
  induction p using List.twoStepInduction with
  | nil => simp [natFlow,UnitFlow.pathFlow]
  | singleton v => simp [natFlow,UnitFlow.pathFlow]
  | cons_cons v u p _ ih =>
    have hv : (i.val=v.val) ↔ i=v := Fin.ext_iff.symm
    have hu : (i.val=u.val) ↔ i=u := Fin.ext_iff.symm
    have jv : (j.val=v.val) ↔ j=v := Fin.ext_iff.symm
    have ju : (j.val=u.val) ↔ j=u := Fin.ext_iff.symm
    simp only [natFlow,List.map_cons,List.tail_cons,List.zip_cons_cons,List.sum_cons,
      UnitFlow.pathFlow,UnitFlow.arc,hv,hu,jv,ju] at *
    rw [ih]
    omega

theorem run_encode (p : List ℕ) (i j : ℕ) :
    run (natInput p i j) = BinaryRational.encode ((natFlow p i j : ℤ) : ℚ) := by
  simp only [run,Function.comp_apply,terms_input,RationalArray.sumWords_encode]
  congr 1
  simp only [natFlow,Int.cast_list_sum,List.map_map,Function.comp_def]
  rfl

def input {n : ℕ} (p : List (Fin n)) (i j : Fin n) : Word :=
  pairBits (pairBits (i.val.bits,j.val.bits),WordList.encode (p.map (fun v => v.val.bits)))

theorem run_input {n : ℕ} (p : List (Fin n)) (i j : Fin n) :
    run (input p i j) = BinaryRational.encode ((UnitFlow.pathFlow p i j : ℤ) : ℚ) := by
  have hh := run_encode (p.map Fin.val) i.val j.val
  simpa only [natInput,List.map_map,Function.comp_def,input,natFlow_fin] using hh

noncomputable def pathFlow : Turing.TM2ComputableInPolyTime
    (fun x : List ℕ × (ℕ × ℕ) => natInput x.1 x.2.1 x.2.2)
    BinaryRational.encode (fun x => ((natFlow x.1 x.2.1 x.2.2 : ℤ) : ℚ)) :=
  run_computes.reencode _ _ (fun x => run_encode x.1 x.2.1 x.2.2)

end UnifiedPSD.BinaryPathFlow
