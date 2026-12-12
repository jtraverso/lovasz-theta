import BlockAllocationDP
import AllocationMessageArithmetic

/-!
# Magnitudes and a common denominator throughout the actual execution

The vertex budget carries the weights of blocks already eliminated.
Removing a leaf transfers its budget to the attachment, so the sum of
remaining block budgets and vertex budgets is exactly conserved.
-/

open scoped BigOperators

namespace UnifiedPSD.AllocationExecutionBounds

open AllocationMessages AllocationMessageArithmetic BlockLeafMessages BlockAllocationDP
open CommonDenominatorBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

def updateBudget (B : Finset V) (p : V) (budget : V → ℚ) (localBound : ℚ) : V → ℚ :=
  fun v => if v = p then localBound + ∑ u ∈ B,budget u
    else if v ∈ B then 0 else budget v

def potential (A : Finset (Finset V)) (localBound : Finset V → ℚ) (budget : V → ℚ) : ℚ :=
  (∑ B ∈ A,localBound B) + ∑ v,budget v

def StateBound (F0 F1 budget : V → ℚ) : Prop :=
  ∀ v,(0 ≤ F0 v ∧ F0 v ≤ budget v) ∧ (0 ≤ F1 v ∧ F1 v ≤ budget v)

omit [Fintype V] [DecidableEq V] in
theorem stateBound_budget_nonneg {F0 F1 budget : V → ℚ}
    (h : StateBound F0 F1 budget) (v : V) : 0 ≤ budget v := (h v).1.1.trans (h v).1.2

theorem sum_updateBudget (B : Finset V) (p : V) (hp : p ∈ B)
    (budget : V → ℚ) (localBound : ℚ) :
    (∑ v,updateBudget B p budget localBound v) = localBound + ∑ v,budget v := by
  have he (v : V) : updateBudget B p budget localBound v =
      (if v ∈ B then 0 else budget v) +
      (if v = p then localBound + ∑ u ∈ B,budget u else 0) := by
    by_cases hvp : v = p
    · subst v; simp [updateBudget,hp]
    · simp [updateBudget,hvp]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hs : (∑ v : V,if v = p then localBound + ∑ u ∈ B,budget u else 0) =
      localBound + ∑ u ∈ B,budget u := by simp
  rw [hs]
  have hi : (∑ v : V,if v ∈ B then budget v else 0) = ∑ v ∈ B,budget v := by
    rw [← Finset.sum_filter]
    simp
  have ht : (∑ v : V,if v ∈ B then 0 else budget v) + (∑ v ∈ B,budget v) =
      ∑ v,budget v := by
    rw [← hi,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  linarith

theorem potential_step {A : Finset (Finset V)} {B : Finset V}
    (hB : B ∈ A) (p : V) (hp : p ∈ B)
    (localBound : Finset V → ℚ) (budget : V → ℚ) :
    potential (A.erase B) localBound (updateBudget B p budget (localBound B)) =
      potential A localBound budget := by
  rw [potential,potential,sum_updateBudget B p hp]
  have he := Finset.sum_erase_add A localBound hB
  linarith

omit [Fintype V] in
theorem update_stateBound (B : Finset V) (p : V) (hp : p ∈ B)
    (F0 F1 budget : V → ℚ) (localBound g0 g1 : ℚ)
    (hF : StateBound F0 F1 budget)
    (hg0 : 0 ≤ g0 ∧ g0 ≤ localBound + ∑ v ∈ B.erase p,budget v)
    (hg1 : 0 ≤ g1 ∧ g1 ≤ localBound + ∑ v ∈ B.erase p,budget v) :
    StateBound (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)
      (updateBudget B p budget localBound) := by
  intro v
  by_cases hvp : v = p
  · subst v
    simp only [updateFree,updateBusy,updateBudget,ite_true]
    have he := Finset.add_sum_erase B budget hp
    have h0 := hF p
    refine ⟨⟨le_trans (add_nonneg h0.1.1 hg0.1) (le_max_left _ _),?_⟩,
      ⟨add_nonneg h0.2.1 hg0.1,?_⟩⟩
    · apply max_le <;> linarith
    · linarith
  · simp only [updateFree,updateBusy,updateBudget,hvp,ite_false]
    by_cases hvB : v ∈ B
    · simp [hvB]
    · simpa [hvB] using hF v

def trace : {A : Finset (Finset V)} → Schedule A →
    (Finset V → Finset V → ℚ) → (V → ℚ) → (V → ℚ) → List ℚ
  | _,.nil,_,F0,_ => [∑ v,F0 v]
  | _,.cons B p _ hp _ tail,localValue,F0,F1 =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    g0 :: g1 :: H0 p :: H1 p :: trace tail localValue H0 H1

theorem trace_length {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ) :
    (trace schedule localValue F0 F1).length = 4 * A.card + 1 := by
  induction schedule generalizing F0 F1 with
  | nil => simp [trace]
  | @cons A B p hB hp hb tail ih =>
    simp only [trace,List.length_cons,ih]
    rw [Finset.card_erase_of_mem hB]
    have hh := Finset.card_pos.mpr ⟨B,hB⟩
    omega

theorem trace_bounds {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (localBound : Finset V → ℚ)
    (hlocal0 : ∀ B ∈ A,0 ≤ localBound B)
    (hlocal : ∀ B ∈ A,∀ S ⊆ B,0 ≤ localValue B S ∧ localValue B S ≤ localBound B)
    (F0 F1 budget : V → ℚ) (hF : StateBound F0 F1 budget) :
    ∀ q ∈ trace schedule localValue F0 F1,
      0 ≤ q ∧ q ≤ potential A localBound budget := by
  induction schedule generalizing F0 F1 budget with
  | nil =>
    intro q hq
    have hq' : q = ∑ v,F0 v := by simpa [trace] using hq
    rw [hq']
    constructor
    · exact Finset.sum_nonneg (fun v _ => (hF v).1.1)
    · simpa [potential] using Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => (hF v).1.2)
  | @cons A B p hB hp hb tail ih =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    let C := updateBudget B p budget (localBound B)
    have hg (t : Bool) : 0 ≤ blockMessage B p hp t (localValue B) F0 F1 ∧
        blockMessage B p hp t (localValue B) F0 F1 ≤
          localBound B + ∑ v ∈ B.erase p,budget v :=
      AllocationMessageArithmetic.blockMessage_bounds B p hp t (localValue B) F0 F1 budget
        (localBound B) (fun S hS => hlocal B hB S (mem_blockStates.mp hS).1)
        (fun v _ => (hF v).1) (fun v _ => (hF v).2)
    have hH : StateBound H0 H1 C := update_stateBound B p hp F0 F1 budget
      (localBound B) g0 g1 hF (hg false) (hg true)
    have hpote : potential (A.erase B) localBound C = potential A localBound budget :=
      potential_step hB p hp localBound budget
    have hcap : localBound B + (∑ v ∈ B.erase p,budget v) ≤ potential A localBound budget := by
      apply add_le_add
      · exact Finset.single_le_sum (fun C hC => hlocal0 C hC) hB
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => stateBound_budget_nonneg hF v)
    have hCb : C p ≤ potential A localBound budget := by
      rw [← hpote]
      have hCsum : C p ≤ ∑ v,C v :=
        Finset.single_le_sum (fun v _ => stateBound_budget_nonneg hH v) (Finset.mem_univ p)
      have hremain : 0 ≤ ∑ B ∈ A.erase B,localBound B :=
        Finset.sum_nonneg (fun D hD => hlocal0 D (Finset.mem_of_mem_erase hD))
      unfold potential
      linarith
    have ht := ih (fun D hD => hlocal0 D (Finset.mem_of_mem_erase hD))
      (fun D hD => hlocal D (Finset.mem_of_mem_erase hD)) H0 H1 C hH
    intro q hq
    change q ∈ g0 :: g1 :: H0 p :: H1 p :: trace tail localValue H0 H1 at hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | hq
    · exact ⟨(hg false).1,(hg false).2.trans hcap⟩
    · exact ⟨(hg true).1,(hg true).2.trans hcap⟩
    · exact ⟨(hH p).1.1,(hH p).1.2.trans hCb⟩
    · exact ⟨(hH p).2.1,(hH p).2.2.trans hCb⟩
    · have hh := ht q hq
      rwa [hpote] at hh

end UnifiedPSD.AllocationExecutionBounds
