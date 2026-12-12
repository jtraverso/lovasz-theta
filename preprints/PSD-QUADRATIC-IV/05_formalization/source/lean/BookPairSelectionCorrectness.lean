import PairRationalOracle

/-! # Exact selection over all coordinate pairs

The finite selector retains both list suffixes, so equal coefficient values
do not erase the positions of the selected coordinates. This module proves
semantic correctness only. The binary-machine bridge is separate.
-/

namespace UnifiedPSD.BookPairSelectionCorrectness

open PairRationalOracle

abbrev Coeff := ℚ × ℚ

structure Record where
  first : List Coeff
  second : List Coeff
  data : PairData

def record (c : ℚ) (i : Coeff) (is : List Coeff) (j : Coeff) (js : List Coeff) : Record :=
  ⟨i :: is, j :: js, pairOracle i.1 j.1 i.2 j.2 c⟩

def choose (old fresh : Option Record) : Option Record :=
  match old, fresh with
  | none, q => q
  | p, none => p
  | some p, some q => if q.data.value ≤ p.data.value then some p else some q

def Best (selected : Option Record) (candidates : List Record) : Prop :=
  match selected with
  | none => candidates = []
  | some p => p ∈ candidates ∧ ∀ q ∈ candidates, q.data.value ≤ p.data.value

theorem best_none : Best none [] := rfl

theorem best_singleton (p : Record) : Best (some p) [p] := by
  refine ⟨by simp, ?_⟩
  intro q hq
  have he : q = p := List.mem_singleton.mp hq
  subst q
  exact le_rfl

theorem choose_best {old fresh : Option Record} {xs ys : List Record}
    (ho : Best old xs) (hf : Best fresh ys) : Best (choose old fresh) (xs ++ ys) := by
  cases old with
  | none =>
    have hx : xs = [] := ho
    simpa [choose, hx] using hf
  | some p =>
    cases fresh with
    | none =>
      have hy : ys = [] := hf
      simpa [choose, hy] using ho
    | some q =>
      obtain ⟨hp, hpmax⟩ := ho
      obtain ⟨hq, hqmax⟩ := hf
      by_cases h : q.data.value ≤ p.data.value
      · rw [choose, ite_eq_left h]
        refine ⟨List.mem_append_left _ hp, ?_⟩
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hpmax r hr
        · exact (hqmax r hr).trans h
      · rw [choose, ite_eq_right h]
        refine ⟨List.mem_append_right _ hq, ?_⟩
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (hpmax r hr).trans (le_of_not_ge h)
        · exact hqmax r hr

theorem foldl_best (ys : List Record) (old : Option Record) (xs : List Record)
    (ho : Best old xs) :
    Best (ys.foldl (fun p q => choose p (some q)) old) (xs ++ ys) := by
  induction ys generalizing old xs with
  | nil => simpa using ho
  | cons y ys ih =>
    have h := ih (choose old (some y)) (xs ++ [y]) (choose_best ho (best_singleton y))
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using h

def rowCandidates (c : ℚ) (i : Coeff) (is : List Coeff) : List Coeff → List Record
  | [] => []
  | j :: js => record c i is j js :: rowCandidates c i is js

def candidates (c : ℚ) : List Coeff → List Record
  | [] => []
  | i :: is => rowCandidates c i is is ++ candidates c is

def rowFold (c : ℚ) (i : Coeff) (is : List Coeff) : List Coeff → Option Record → Option Record
  | [], best => best
  | j :: js, best => rowFold c i is js (choose best (some (record c i is j js)))

def bookFold (c : ℚ) : List Coeff → Option Record → Option Record
  | [], best => best
  | i :: is, best => bookFold c is (choose best (rowFold c i is is none))

theorem rowFold_eq_foldl (c : ℚ) (i : Coeff) (is js : List Coeff) (old : Option Record) :
    rowFold c i is js old =
      (rowCandidates c i is js).foldl (fun p q => choose p (some q)) old := by
  induction js generalizing old with
  | nil => rfl
  | cons j js ih => simpa only [rowFold, rowCandidates, List.foldl_cons] using ih _

theorem rowFold_best (c : ℚ) (i : Coeff) (is js : List Coeff)
    (old : Option Record) (xs : List Record) (ho : Best old xs) :
    Best (rowFold c i is js old) (xs ++ rowCandidates c i is js) := by
  rw [rowFold_eq_foldl]
  exact foldl_best _ _ _ ho

theorem bookFold_best (c : ℚ) (qs : List Coeff)
    (old : Option Record) (xs : List Record) (ho : Best old xs) :
    Best (bookFold c qs old) (xs ++ candidates c qs) := by
  induction qs generalizing old xs with
  | nil => simpa [bookFold, candidates] using ho
  | cons i is ih =>
    have hrow : Best (rowFold c i is is none) (rowCandidates c i is is) := by
      simpa using rowFold_best c i is is none [] best_none
    have h := ih (choose old (rowFold c i is is none))
      (xs ++ rowCandidates c i is is) (choose_best ho hrow)
    simpa only [bookFold, candidates, List.append_assoc] using h

theorem record_mem_rowCandidates (c : ℚ) (i : Coeff) (is before : List Coeff)
    (j : Coeff) (after : List Coeff) :
    record c i is j after ∈ rowCandidates c i is (before ++ j :: after) := by
  induction before with
  | nil => simp [rowCandidates]
  | cons b before ih => simp only [List.cons_append, rowCandidates, List.mem_cons]; exact Or.inr ih

/-- Every two distinct ordered positions occur, without a distinctness
assumption on their coefficient values. -/
theorem record_mem_candidates (c : ℚ) (before : List Coeff) (i : Coeff)
    (middle : List Coeff) (j : Coeff) (after : List Coeff) :
    record c i (middle ++ j :: after) j after ∈
      candidates c (before ++ i :: (middle ++ j :: after)) := by
  induction before with
  | nil =>
    exact List.mem_append_left _ (record_mem_rowCandidates c i _ middle j after)
  | cons b before ih =>
    exact List.mem_append_right _ ih

theorem candidates_ne_nil (c : ℚ) (qs : List Coeff) (hqs : 2 ≤ qs.length) :
    candidates c qs ≠ [] := by
  cases qs with
  | nil => simp at hqs
  | cons i is =>
    cases is with
    | nil => simp at hqs
    | cons j js => simp [candidates, rowCandidates]

/-- A selected record attains the maximum over the complete triangular
pair enumeration. Empty/singleton inputs are handled by `bookFold_best`. -/
theorem bookFold_attains (c : ℚ) (qs : List Coeff) (hqs : 2 ≤ qs.length) :
    ∃ p : Record, bookFold c qs none = some p ∧ p ∈ candidates c qs ∧
      ∀ q ∈ candidates c qs, q.data.value ≤ p.data.value := by
  have h : Best (bookFold c qs none) (candidates c qs) := by
    simpa using bookFold_best c qs none [] best_none
  cases hs : bookFold c qs none with
  | none =>
    rw [hs] at h
    exact False.elim (candidates_ne_nil c qs hqs h)
  | some p =>
    rw [hs] at h
    exact ⟨p, rfl, h⟩

end UnifiedPSD.BookPairSelectionCorrectness
