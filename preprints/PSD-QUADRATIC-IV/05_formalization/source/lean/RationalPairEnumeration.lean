import PairRationalOracle
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic

/-! # The actual finite table of coordinate-pair oracle calls

The evaluator enumerates two-element sublists of the coordinate list.
The counter belongs to the recursion itself: exactly one triangle-oracle
call is charged for each valid coordinate pair, and every pair is valid.
This is an oracle-call count, not a claim about a weighted-matching machine.
-/

namespace UnifiedPSD.RationalPairEnumeration

open PairRationalOracle RationalHeightBounds

def coordinatePairs (n : ℕ) : List (List (Fin n)) := (List.finRange n).sublistsLen 2

def evaluatePairs {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    List (List (Fin n)) → List PairData × ℕ
  | [] => ([], 0)
  | l :: ls =>
    let rest := evaluatePairs a b c ls
    match l with
    | [i, j] => (pairOracle (a i) (a j) (b i) (b j) c :: rest.1, rest.2 + 1)
    | _ => rest

def pairTable {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : List PairData × ℕ :=
  evaluatePairs a b c (coordinatePairs n)

theorem coordinatePairs_length (n : ℕ) : (coordinatePairs n).length = n.choose 2 := by
  simp [coordinatePairs, List.length_sublistsLen]

theorem coordinatePairs_valid {n : ℕ} {l : List (Fin n)}
    (hl : l ∈ coordinatePairs n) : ∃ i j, i < j ∧ l = [i, j] := by
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hl
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hlen
  refine ⟨i, j, ?_, rfl⟩
  have h := (List.sortedLT_finRange n).pairwise.sublist hsub
  simpa using h

theorem pair_mem_coordinatePairs {n : ℕ} (i j : Fin n) (hij : i < j) :
    [i, j] ∈ coordinatePairs n := by
  apply List.mem_sublistsLen.mpr
  refine ⟨?_, rfl⟩
  apply List.sublist_of_subperm_of_pairwise (r := (· < ·))
  · apply List.subperm_of_subset
    · simp [hij.ne]
    · intro k _
      exact List.mem_finRange k
  · simpa using hij
  · exact (List.sortedLT_finRange n).pairwise

theorem coordinatePairs_cover {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    [i, j] ∈ coordinatePairs n ∨ [j, i] ∈ coordinatePairs n := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (pair_mem_coordinatePairs i j h)
  · exact Or.inr (pair_mem_coordinatePairs j i h)

theorem coordinatePairs_nodup (n : ℕ) : (coordinatePairs n).Nodup :=
  List.nodup_sublistsLen 2 (List.nodup_finRange n)

theorem evaluatePairs_lengths {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (ls : List (List (Fin n))) (hls : ∀ l ∈ ls, l.length = 2) :
    (evaluatePairs a b c ls).1.length = ls.length ∧
      (evaluatePairs a b c ls).2 = ls.length := by
  induction ls with
  | nil => simp [evaluatePairs]
  | cons l ls ih =>
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp (hls l (by simp))
    have htail : ∀ l ∈ ls, l.length = 2 := fun l hl => hls l (by simp [hl])
    simpa [evaluatePairs] using ih htail

/-- Exactly one call per unordered coordinate pair. -/
theorem pairTable_calls {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    (pairTable a b c).1.length = n.choose 2 ∧
      (pairTable a b c).2 = n.choose 2 := by
  have h := evaluatePairs_lengths a b c (coordinatePairs n)
    (fun l hl => List.length_of_sublistsLen hl)
  simpa [pairTable, coordinatePairs_length] using h

theorem book_pairTable_calls (m : ℕ) (a b : Fin (m + 2) → ℚ) (c : ℚ) :
    (pairTable a b c).2 = (m + 2) * (m + 1) / 2 := by
  rw [(pairTable_calls a b c).2, Nat.choose_two_right]
  congr 2

theorem mem_evaluatePairs_iff {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (ls : List (List (Fin n))) (q : PairData) :
    q ∈ (evaluatePairs a b c ls).1 ↔
      ∃ i j, [i, j] ∈ ls ∧ q = pairOracle (a i) (a j) (b i) (b j) c := by
  induction ls with
  | nil => simp [evaluatePairs]
  | cons l ls ih =>
    cases l with
    | nil => simp [evaluatePairs, ih]
    | cons i l =>
      cases l with
      | nil => simp [evaluatePairs, ih]
      | cons j l =>
        cases l with
        | nil =>
          simp only [evaluatePairs, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨k, h, hmem, heq⟩)
            · exact ⟨i, j, Or.inl rfl, rfl⟩
            · exact ⟨k, h, Or.inr hmem, heq⟩
          · rintro ⟨k, h, heq | hmem, hq⟩
            · have hk : k = i := by simpa using congrArg List.head? heq
              have hh : h = j := by simpa using congrArg (fun l => l.drop 1) heq
              subst k
              subst h
              exact Or.inl hq
            · exact Or.inr ⟨k, h, hmem, hq⟩
        | cons k l => simp [evaluatePairs, ih]

theorem pairTable_binary_lengths {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (L : ℕ)
    (ha : ∀ i, BitsBound (a i) L) (hb : ∀ i, BitsBound (b i) L)
    (hc : BitsBound c L) (q : PairData) (hq : q ∈ (pairTable a b c).1) :
    ∀ v ∈ [q.u₁sq, q.u₂sq, q.v₁sq, q.v₂sq, q.dotsq, q.value],
      v.num.natAbs.size ≤ 64 * (L + 1) + 1 ∧ v.den.size ≤ 64 * (L + 1) + 1 := by
  obtain ⟨i, j, _, rfl⟩ := (mem_evaluatePairs_iff a b c (coordinatePairs n) q).mp hq
  exact pairOracle_binary_lengths (a i) (a j) (b i) (b j) c L
    (ha i) (ha j) (hb i) (hb j) hc

end UnifiedPSD.RationalPairEnumeration
