import BinaryCapacityScaling
import Mathlib.Data.Vector.Basic

/-! # Materialized residual search and actual predicate-call accounting

Every search round stores its table in a `Vector` (backed by an array).
The counter is produced by the same first-success scans that return the
predecessors; it counts calls of the residual predicate, including failed
candidates. No time bound is assigned to an arbitrary predicate.
-/

namespace UnifiedPSD.MaterializedResidualSearch

open OAI.BinaryMatching
open scoped BigOperators

variable {n : ℕ}

abbrev StoredTable (n : ℕ) := Vector (Option (List (Fin n))) n

def read (p : StoredTable n) : ResidualSearch.Table n := fun v => p[v.val]

def freeze (p : ResidualSearch.Table n) : StoredTable n := Vector.ofFn p

@[simp] theorem read_freeze (p : ResidualSearch.Table n) : read (freeze p) = p := by
  funext v
  simp [read, freeze]

/-- A first-success scan, returning both its result and actual predicate calls. -/
def findCount {α : Type*} (pred : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | x :: xs => if pred x then (some x, 1) else
      let r := findCount pred xs
      (r.1, r.2 + 1)

@[simp] theorem findCount_fst {α : Type*} (pred : α → Bool) (xs : List α) :
    (findCount pred xs).1 = xs.find? pred := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [findCount, List.find?_cons]; split_ifs <;> simp_all

theorem findCount_calls {α : Type*} (pred : α → Bool) (xs : List α) :
    (findCount pred xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [findCount]
  | cons x xs ih => simp only [findCount]; split_ifs <;> simp_all

def nextVertex (R : Fin n → Fin n → Prop) [DecidableRel R]
    (p : StoredTable n) (v : Fin n) : Option (List (Fin n)) × ℕ :=
  match read p v with
  | some l => (some l, 0)
  | none =>
      let r := findCount (fun u => decide (R u v) && (read p u).isSome) (List.finRange n)
      (r.1.bind (fun u => (read p u).map (fun l => v :: l)), r.2)

@[simp] theorem nextVertex_fst (R : Fin n → Fin n → Prop) [DecidableRel R]
    (p : StoredTable n) (v : Fin n) :
    (nextVertex R p v).1 = ResidualSearch.step R (read p) v := by
  unfold nextVertex ResidualSearch.step
  cases hp : read p v with
  | some l => rfl
  | none =>
      simp only [findCount_fst]
      change (ResidualSearch.predecessor R (read p) v).bind _ = _
      cases ResidualSearch.predecessor R (read p) v <;> rfl

theorem nextVertex_calls (R : Fin n → Fin n → Prop) [DecidableRel R]
    (p : StoredTable n) (v : Fin n) : (nextVertex R p v).2 ≤ n := by
  unfold nextVertex
  cases read p v with
  | some l => exact Nat.zero_le _
  | none => simpa only [List.length_finRange] using
      findCount_calls (fun u => decide (R u v) && (read p u).isSome) (List.finRange n)

/-- The `Vector.ofFn` materializes each vertex result once per round. -/
def step (R : Fin n → Fin n → Prop) [DecidableRel R] (p : StoredTable n) :
    StoredTable n × ℕ :=
  let out := Vector.ofFn (nextVertex R p)
  (out.map Prod.fst, (out.toList.map Prod.snd).sum)

@[simp] theorem step_read (R : Fin n → Fin n → Prop) [DecidableRel R] (p : StoredTable n) :
    read (step R p).1 = ResidualSearch.step R (read p) := by
  funext v
  simp [step, read]

theorem step_calls (R : Fin n → Fin n → Prop) [DecidableRel R] (p : StoredTable n) :
    (step R p).2 ≤ n * n := by
  simp only [step, Vector.toList_ofFn, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  calc
    ∑ v : Fin n, (nextVertex R p v).2 ≤ ∑ _v : Fin n, n :=
      Finset.sum_le_sum (fun v _ => nextVertex_calls R p v)
    _ = n * n := by simp

def search (R : Fin n → Fin n → Prop) [DecidableRel R] (a : Fin n) :
    ℕ → StoredTable n × ℕ
  | 0 => (freeze (ResidualSearch.initial a), 0)
  | k + 1 =>
      let prev := search R a k
      let cur := step R prev.1
      (cur.1, prev.2 + cur.2)

@[simp] theorem search_read (R : Fin n → Fin n → Prop) [DecidableRel R]
    (a : Fin n) (k : ℕ) : read (search R a k).1 = ResidualSearch.search R a k := by
  induction k with
  | zero => simp [search, ResidualSearch.search]
  | succ k ih => simp only [search, step_read, ih, ResidualSearch.search]

theorem search_calls (R : Fin n → Fin n → Prop) [DecidableRel R]
    (a : Fin n) (k : ℕ) : (search R a k).2 ≤ k * (n * n) := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
      change (search R a k).2 + (step R (search R a k).1).2 ≤ _
      calc
        _ ≤ k * (n * n) + n * n := Nat.add_le_add ih (step_calls R _)
        _ = (k + 1) * (n * n) := by ring

/-- Stored paths never repeat vertices, so each has at most `n` entries. -/
theorem search_path_length (R : Fin n → Fin n → Prop) [DecidableRel R]
    (a : Fin n) (k : ℕ) (v : Fin n) (l : List (Fin n))
    (hl : read (search R a k).1 v = some l) : l.length ≤ n := by
  rw [search_read] at hl
  simpa using (ResidualSearch.good_search R a k).simple v l hl |>.length_le_card

/-- All stored paths together contain at most `n^2` vertex indices. -/
theorem search_storage (R : Fin n → Fin n → Prop) [DecidableRel R]
    (a : Fin n) (k : ℕ) :
    ∑ v : Fin n, ((read (search R a k).1 v).getD []).length ≤ n * n := by
  calc
    _ ≤ ∑ _v : Fin n, n := by
      apply Finset.sum_le_sum
      intro v _
      cases h : read (search R a k).1 v with
      | none => simp
      | some l => exact search_path_length R a k v l h
    _ = n * n := by simp

end UnifiedPSD.MaterializedResidualSearch
