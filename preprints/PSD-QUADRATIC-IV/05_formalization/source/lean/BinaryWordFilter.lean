import BinaryFiniteBool
import BinaryWordLists

/-! # Polynomial filtering of encoded lists with a shared context -/

namespace UnifiedPSD.BinaryWordFilter
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool

noncomputable def item (p : Word → Bool) (x : Word) : Word :=
  if p x then cons (discardPrefix x) [] else []
noncomputable def item_computes {p : Word → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (item p) :=
  hp.cond (cons_computes discardPrefix_computes (const_computes [])) (const_computes [])

noncomputable def run (p : Word → Bool) : Word → Word := BinaryWordLists.flatMapWith (item p)
noncomputable def run_computes {p : Word → Bool} (hp : PolyComputes (fun x => [p x])) :
    PolyComputes (run p) := BinaryWordLists.flatMapWith_computes (item_computes hp)

theorem flatMap_filter {α : Type*} (p : α → Bool) (xs : List α) :
    xs.flatMap (fun a => if p a then [a] else []) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,ih]

theorem run_map {α : Type*} (p : Word → Bool) (ctx : Word) (code : α → Word)
    (q : α → Bool) (xs : List α) (hp : ∀ a ∈ xs,p (pairBits (ctx,code a)) = q a) :
    run p (pairBits (ctx,encode (xs.map code))) = encode ((xs.filter q).map code) := by
  rw [run,← flatMap_filter q xs]
  apply BinaryWordLists.flatMapWith_map
  intro a ha
  rw [item,hp a ha,discardPrefix_pairBits]
  cases q a <;> rfl

end UnifiedPSD.BinaryWordFilter
