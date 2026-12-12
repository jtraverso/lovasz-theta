import BinaryFiniteBool
import BinaryWordLists

/-! # Deduplication of binary word lists with a linear storage invariant

The stored list never grows beyond the total encoded length of the input
processed so far. Membership is an actual verified scan over stored words.
-/

namespace UnifiedPSD.BinaryWordDedup

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool

attribute [local irreducible] BinaryFiniteBool.any WordList.Fold.run

def push {α : Type*} [DecidableEq α] (xs : List α) (a : α) : List α :=
  if a ∈ xs then xs else a :: xs
def dedup {α : Type*} [DecidableEq α] (xs : List α) : List α := xs.foldl push []

theorem push_nodup {α : Type*} [DecidableEq α] (xs : List α) (a : α) (h : xs.Nodup) :
    (push xs a).Nodup := by
  unfold push
  split_ifs with ha
  · exact h
  · exact List.nodup_cons.mpr ⟨ha,h⟩

theorem fold_nodup {α : Type*} [DecidableEq α] (xs acc : List α) (ha : acc.Nodup) :
    (xs.foldl push acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih => exact ih _ (push_nodup acc x ha)

theorem fold_toFinset {α : Type*} [DecidableEq α] (xs acc : List α) :
    (xs.foldl push acc).toFinset = xs.toFinset ∪ acc.toFinset := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    ext a
    by_cases hx : x ∈ acc <;> simp [push,hx]

theorem dedup_nodup {α : Type*} [DecidableEq α] (xs : List α) : (dedup xs).Nodup :=
  fold_nodup xs [] (by simp)

theorem dedup_toFinset {α : Type*} [DecidableEq α] (xs : List α) :
    (dedup xs).toFinset = xs.toFinset := by
  simpa [dedup] using fold_toFinset xs []

def item : Word → Word := extractPrefix ∘ discardPrefix
def accum : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def item_computes : PolyComputes item := discardPrefix_computes.comp extractPrefix_computes
noncomputable def accum_computes : PolyComputes accum := discardPrefix_computes.comp discardPrefix_computes
noncomputable def contains (x : Word) : Bool := any wordEq (pairBits (item x,accum x))
noncomputable def contains_computes : PolyComputes (fun x => [contains x]) :=
  (item_computes.pair accum_computes).comp (any_computes wordEq_computes)

noncomputable def step (x : Word) : Word := if contains x then accum x else cons (item x) (accum x)
noncomputable def step_computes : PolyComputes step :=
  contains_computes.cond accum_computes (cons_computes item_computes accum_computes)

theorem step_encode (ctx a : Word) (xs : List Word) :
    Fold.operation step ctx (encode xs) a = encode (push xs a) := by
  simp only [Fold.operation,step,contains,item,accum,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,any_encode,wordEq_pair]
  have he : xs.any (fun b => decide (a = b)) = decide (a ∈ xs) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  rw [he]
  simp only [push,decide_eq_true_eq]
  split_ifs <;> rfl

theorem fold_encode (ctx : Word) (xs acc : List Word) :
    xs.foldl (Fold.operation step ctx) (encode acc) = encode (xs.foldl push acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,step_encode,ih,List.foldl_cons]

theorem fold_length (xs acc : List Word) :
    (encode (xs.foldl push acc)).length ≤ (encode xs).length + (encode acc).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    have h := ih (push acc x)
    have hp : (encode (push acc x)).length ≤ 2*x.length+(encode acc).length+2 := by
      by_cases hx : x ∈ acc
      · simp only [push,hx,ite_true]
        omega
      · simp only [push,hx,ite_false,encode,length_cons]
        omega
    simp only [encode,length_cons]
    omega

noncomputable def run (x : Word) : Word :=
  Fold.run step (4*Polynomial.X+4) (Fold.pack x [] [])
noncomputable def run_computes : PolyComputes run :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (Fold.run_computes step_computes (4*Polynomial.X+4))

theorem run_input (xs : List Word) : run (encode xs) = encode (dedup xs) := by
  rw [run,Fold.run_encode step (4*Polynomial.X+4) [] [] xs (encode xs).length]
  · exact fold_encode [] xs []
  · intro k
    rw [show ([] : Word) = encode ([] : List Word) from rfl,fold_encode]
    have h := fold_length (xs.take k) []
    have ht := length_encode_take xs k
    simp only [encode,List.length_nil,Nat.add_zero] at h
    exact h.trans ht
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Fold.length_pack,List.length_nil]
    omega

theorem map_push {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) (a : α) :
    push (xs.map f) (f a) = (push xs a).map f := by
  have hm : f a ∈ xs.map f ↔ a ∈ xs := by simp [hf.eq_iff]
  simp only [push,hm]
  split_ifs <;> rfl

theorem map_fold {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs acc : List α) :
    (xs.map f).foldl push (acc.map f) = (xs.foldl push acc).map f := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,map_push f hf,ih,List.foldl_cons]

theorem run_map {α : Type*} [DecidableEq α] (f : α → Word) (hf : Function.Injective f) (xs : List α) :
    run (encode (xs.map f)) = encode ((dedup xs).map f) := by
  rw [run_input]
  exact congrArg encode (map_fold f hf xs [])

end UnifiedPSD.BinaryWordDedup
