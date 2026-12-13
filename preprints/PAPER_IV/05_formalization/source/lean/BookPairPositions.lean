import BookPairSelectionCorrectness
import Mathlib.Data.List.TakeDrop

/-! # The pair scan retains the actual coordinate indices

Suffix lengths determine the selected positions. The proofs do not assume
that coefficient values are distinct.
-/

namespace UnifiedPSD.BookPairPositions

open BookPairSelectionCorrectness PairRationalOracle

theorem row_record_mem (c : ℚ) (i : Coeff) (is js : List Coeff) (k : Fin js.length) :
    record c i is (js.get k) (js.drop (k.val + 1)) ∈ rowCandidates c i is js := by
  induction js with
  | nil => exact Fin.elim0 k
  | cons j js ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih k)

theorem row_mem_origin (c : ℚ) (i : Coeff) (is js : List Coeff)
    (p : Record) (hp : p ∈ rowCandidates c i is js) :
    ∃ k : Fin js.length, p = record c i is (js.get k) (js.drop (k.val + 1)) := by
  induction js with
  | nil => simp [rowCandidates] at hp
  | cons j js ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := ih hp
      exact ⟨k.succ, hk⟩

/-- Each generated record comes from an actual ordered pair of positions. -/
theorem mem_candidates_indices (c : ℚ) (qs : List Coeff) (p : Record)
    (hp : p ∈ candidates c qs) :
    ∃ i j : Fin qs.length, i < j ∧
      p.first = qs.drop i.val ∧ p.second = qs.drop j.val ∧
      p.data = pairOracle (qs.get i).1 (qs.get j).1 (qs.get i).2 (qs.get j).2 c := by
  induction qs with
  | nil => simp [candidates] at hp
  | cons a qs ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, rfl⟩ := row_mem_origin c a qs qs p hp
      refine ⟨0, k.succ, by simp, rfl, ?_, rfl⟩
      change qs.get k :: qs.drop (k.val + 1) = qs.drop k.val
      exact (List.drop_eq_getElem_cons k.isLt).symm
    · obtain ⟨i, j, hij, hfirst, hsecond, hdata⟩ := ih hp
      exact ⟨i.succ, j.succ, by simpa using hij, hfirst, hsecond, hdata⟩

/-- Every ordered pair of distinct positions is included in the scan. -/
theorem pair_present (c : ℚ) (qs : List Coeff) :
    ∀ i j : Fin qs.length, i < j →
      ∃ p ∈ candidates c qs,
        p.data = pairOracle (qs.get i).1 (qs.get j).1 (qs.get i).2 (qs.get j).2 c := by
  induction qs with
  | nil => intro i; exact Fin.elim0 i
  | cons a qs ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact False.elim (lt_irrefl (0 : Fin (a :: qs).length) h)
      · intro _
        exact ⟨record c a qs (qs.get j) (qs.drop (j.val + 1)),
          List.mem_append_left _ (row_record_mem c a qs qs j), rfl⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact False.elim (Nat.not_lt_zero _ h)
      · intro h
        obtain ⟨p, hp, he⟩ := ih i j (by simpa using h)
        exact ⟨p, List.mem_append_right _ hp, he⟩

/-- The selected indices are computed from the retained suffix lengths. -/
theorem mem_candidates_positions (c : ℚ) (qs : List Coeff) (p : Record)
    (hp : p ∈ candidates c qs) :
    ∃ i j : Fin qs.length, i < j ∧
      i.val = qs.length - p.first.length ∧
      j.val = qs.length - p.second.length ∧
      p.data = pairOracle (qs.get i).1 (qs.get j).1 (qs.get i).2 (qs.get j).2 c := by
  obtain ⟨i, j, hij, hi, hj, hdata⟩ := mem_candidates_indices c qs p hp
  refine ⟨i, j, hij, ?_, ?_, hdata⟩
  · rw [hi, List.length_drop]
    omega
  · rw [hj, List.length_drop]
    omega

end UnifiedPSD.BookPairPositions
