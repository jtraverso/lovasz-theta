import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! Universal reconstruction from a matching-value oracle.

The program makes at most two value queries per removed edge. Its output
is an actual optimum, for arbitrary signed rational weights. This is a
relative reduction: this file does not claim that the value oracle itself
has polynomial running time. That separate implementation must be supplied
before this reduction can certify a polynomial-time matching algorithm.
-/

open scoped BigOperators
namespace UnifiedPSD.WeightedMatchingRecovery

variable {E : Type*} [LinearOrder E]
variable (C : E → E → Prop) [DecidableRel C]

def Feasible (A M : Finset E) : Prop := M ⊆ A ∧ (M : Set E).Pairwise C

def score (w : E → ℚ) (M : Finset E) : ℚ := ∑ e ∈ M, w e

/-- The specification of each individual value query, not a running-time
assumption and not a claimed implementation of that query. -/
def ValueOracle (w : E → ℚ) (value : Finset E → ℚ) : Prop :=
  ∀ A, (∃ M, Feasible C A M ∧ score w M = value A) ∧
    ∀ M, Feasible C A M → score w M ≤ value A

def compatibleRemainder (A : Finset E) (e : E) : Finset E :=
  (A.erase e).filter (C e)

theorem remainder_subset (A : Finset E) (e : E) : compatibleRemainder C A e ⊆ A :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

theorem remainder_card_lt {A : Finset E} {e : E} (he : e ∈ A) :
    (compatibleRemainder C A e).card < A.card :=
  (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem he)

omit [LinearOrder E] [DecidableRel C] in
theorem feasible_mono {A B M : Finset E} (hAB : A ⊆ B)
    (hM : Feasible C A M) : Feasible C B M := ⟨hM.1.trans hAB, hM.2⟩

theorem feasible_insert (hsym : ∀ e f, C e f → C f e)
    {A M : Finset E} {e : E} (he : e ∈ A)
    (hM : Feasible C (compatibleRemainder C A e) M) :
    Feasible C A (insert e M) := by
  refine ⟨Finset.insert_subset he (hM.1.trans (remainder_subset C A e)), ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hxy rfl).elim
  · exact (Finset.mem_filter.mp (hM.1 hy)).2
  · exact hsym _ _ (Finset.mem_filter.mp (hM.1 hx)).2
  · exact hM.2 hx hy hxy

theorem erased_feasible {A M : Finset E} {e : E}
    (hM : Feasible C A M) (he : e ∈ M) :
    Feasible C (compatibleRemainder C A e) (M.erase e) := by
  refine ⟨?_, hM.2.mono (Finset.erase_subset _ _)⟩
  intro f hf
  obtain ⟨hne, hfm⟩ := Finset.mem_erase.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hM.1 hfm⟩,
    hM.2 he hfm hne.symm⟩

omit [LinearOrder E] [DecidableRel C] in
theorem value_empty (w : E → ℚ) (value : Finset E → ℚ)
    (hv : ValueOracle C w value) : value ∅ = 0 := by
  obtain ⟨M, hM, hm⟩ := (hv ∅).1
  have he : M = ∅ := Finset.subset_empty.mp hM.1
  simpa [he, score] using hm.symm

omit [DecidableRel C] in
theorem value_erase_le (w : E → ℚ) (value : Finset E → ℚ)
    (hv : ValueOracle C w value) (A : Finset E) (e : E) : value (A.erase e) ≤ value A := by
  obtain ⟨M, hM, hm⟩ := (hv (A.erase e)).1
  rw [← hm]
  exact (hv A).2 M (feasible_mono C (Finset.erase_subset _ _) hM)

theorem forced_value (hsym : ∀ e f, C e f → C f e)
    (w : E → ℚ) (value : Finset E → ℚ) (hv : ValueOracle C w value)
    {A : Finset E} {e : E} (he : e ∈ A) (hne : value (A.erase e) ≠ value A) :
    value A = w e + value (compatibleRemainder C A e) := by
  apply le_antisymm
  · obtain ⟨M, hM, hm⟩ := (hv A).1
    have hem : e ∈ M := by
      by_contra hem
      have hsub : M ⊆ A.erase e := by
        intro f hf
        exact Finset.mem_erase.mpr ⟨fun h => hem (h ▸ hf), hM.1 hf⟩
      have hb := (hv (A.erase e)).2 M ⟨hsub, hM.2⟩
      rw [hm] at hb
      exact hne (le_antisymm (value_erase_le C w value hv A e) hb)
    have hbound := (hv (compatibleRemainder C A e)).2 (M.erase e)
      (erased_feasible C hM hem)
    have hscore : score w M = w e + score w (M.erase e) := by
      exact (Finset.add_sum_erase M w hem).symm
    rw [← hm, hscore]
    linarith
  · obtain ⟨M, hM, hm⟩ := (hv (compatibleRemainder C A e)).1
    have hnot : e ∉ M := by
      intro hem
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hM.1 hem)).1).1 rfl
    have hb := (hv A).2 (insert e M) (feasible_insert C hsym he hM)
    simpa [score, Finset.sum_insert hnot, ← hm] using hb

/-- The second component counts the two value queries at each nonempty
recursive call. All other operations are explicit finite-set operations. -/
def recover (value : Finset E → ℚ) (A : Finset E) : Finset E × ℕ :=
  if hA : A.Nonempty then
    let e := A.min' hA
    let without := A.erase e
    if value without = value A then
      let child := recover value without
      (child.1, child.2 + 2)
    else
      let child := recover value (compatibleRemainder C A e)
      (insert e child.1, child.2 + 2)
  else (∅, 0)
termination_by A.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Finset.min'_mem A hA)
  · exact remainder_card_lt C (Finset.min'_mem A hA)

/-- Correctness and the actual query-counter bound, including empty edge
sets and signed/zero weights. The compatibility relation need only be symmetric. -/
theorem recover_correct (hsym : ∀ e f, C e f → C f e)
    (w : E → ℚ) (value : Finset E → ℚ) (hv : ValueOracle C w value) (A : Finset E) :
    Feasible C A (recover C value A).1 ∧
      score w (recover C value A).1 = value A ∧
      (recover C value A).2 ≤ 2 * A.card := by
  refine Finset.strongInductionOn A ?_
  intro A ih
  by_cases hA : A.Nonempty
  · let e := A.min' hA
    have he : e ∈ A := Finset.min'_mem A hA
    have hsmall := Finset.card_erase_lt_of_mem he
    by_cases hsame : value (A.erase e) = value A
    · have hc := ih (A.erase e) (Finset.erase_ssubset he)
      rw [recover]
      simp only [hA, dite_true]
      change Feasible C A
        (if value (A.erase e) = value A then
          ((recover C value (A.erase e)).1, (recover C value (A.erase e)).2 + 2)
         else
          (insert e (recover C value (compatibleRemainder C A e)).1,
           (recover C value (compatibleRemainder C A e)).2 + 2)).1 ∧ _
      simp only [show A.min' hA = e from rfl, hsame, ite_true]
      refine ⟨feasible_mono C (Finset.erase_subset _ _) hc.1, hc.2.1.trans hsame, ?_⟩
      have hb := hc.2.2
      omega
    · have hrsmall := remainder_card_lt C he
      have hc := ih (compatibleRemainder C A e)
        (lt_of_le_of_lt (Finset.filter_subset _ _) (Finset.erase_ssubset he))
      have hnot : e ∉ (recover C value (compatibleRemainder C A e)).1 := by
        intro hem
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hc.1.1 hem)).1).1 rfl
      rw [recover]
      simp only [hA, dite_true]
      change Feasible C A
        (if value (A.erase e) = value A then
          ((recover C value (A.erase e)).1, (recover C value (A.erase e)).2 + 2)
         else
          (insert e (recover C value (compatibleRemainder C A e)).1,
           (recover C value (compatibleRemainder C A e)).2 + 2)).1 ∧ _
      simp only [show A.min' hA = e from rfl, hsame, ite_false]
      refine ⟨feasible_insert C hsym he hc.1, ?_, ?_⟩
      · change (∑ f ∈ insert e (recover C value (compatibleRemainder C A e)).1, w f) = _
        rw [Finset.sum_insert hnot]
        change w e + score w (recover C value (compatibleRemainder C A e)).1 = _
        rw [hc.2.1, forced_value C hsym w value hv he hsame]
      · have hb := hc.2.2
        omega
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    rw [recover]
    simp only [Finset.not_nonempty_empty, dite_false]
    refine ⟨⟨by simp, by simp⟩, ?_, by simp⟩
    simpa [score] using (value_empty C w value hv).symm

end UnifiedPSD.WeightedMatchingRecovery
