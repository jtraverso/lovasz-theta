import BlockAllocationDP

/-!
# Replacement of exact block messages by certified local algorithms

The evaluator is called twice at each block and the free/busy invariant
is propagated through every call. Concrete local algorithms prove the
certificate separately; no global optimality is assumed here.
-/

open scoped BigOperators

namespace UnifiedPSD.BlockFastDP

open BlockAllocationDP BlockLeafMessages AllocationMessages

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Evaluator (V : Type*) [DecidableEq V] :=
  (B : Finset V) → (p : V) → p ∈ B → Bool → (V → ℚ) → (V → ℚ) → ℚ

def runWith : {A : Finset (Finset V)} → Schedule A → Evaluator V →
    (V → ℚ) → (V → ℚ) → ℚ
  | _,.nil,_,F0,_ => ∑ v,F0 v
  | _,.cons B p _ hp _ tail,evaluate,F0,F1 =>
    let g0 := evaluate B p hp false F0 F1
    let g1 := evaluate B p hp true F0 F1
    runWith tail evaluate (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)

def queryCount : {A : Finset (Finset V)} → Schedule A → ℕ
  | _,.nil => 0
  | _,.cons _ _ _ _ _ tail => queryCount tail + 2

omit [Fintype V] in
theorem queryCount_eq {A : Finset (Finset V)} (schedule : Schedule A) :
    queryCount schedule = 2 * A.card := by
  induction schedule with
  | nil => simp [queryCount]
  | cons B p hB hp hb tail ih =>
    rw [queryCount,ih,Finset.card_erase_of_mem hB]
    have hh := Finset.card_pos.mpr ⟨B,hB⟩
    omega

/-- Each finite local identity may replace the full selected-set maximum
throughout the execution. The nonpositive-charge invariant is proved
for the recursively updated messages. -/
theorem runWith_eq_run {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (evaluate : Evaluator V)
    (heval : ∀ B ∈ A, ∀ p (hp : p ∈ B) t F0 F1,
      (∀ v,F1 v ≤ F0 v) →
      evaluate B p hp t F0 F1 = blockMessage B p hp t (localValue B) F0 F1)
    (F0 F1 : V → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    runWith schedule evaluate F0 F1 = run schedule localValue F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil => rfl
  | cons B p hB hp hb tail ih =>
    simp only [runWith,run,heval B hB p hp false F0 F1 hfree,
      heval B hB p hp true F0 F1 hfree]
    apply ih
    · intro C hC
      exact heval C (Finset.mem_of_mem_erase hC)
    · exact update_free_ge_busy B p F0 F1 _ _ hfree

/-- Exact selected-set correctness and backtracking are inherited by
every certified implementation of the local calls. -/
theorem runWith_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (evaluate : Evaluator V)
    (heval : ∀ B ∈ A, ∀ p (hp : p ∈ B) t F0 F1,
      (∀ v,F1 v ≤ F0 v) →
      evaluate B p hp t F0 F1 = blockMessage B p hp t (localValue B) F0 F1) :
    (∃ s : BlockAllocationStates.Selection V,BlockAllocationStates.Feasible A s ∧
      (∑ B ∈ A,localValue B (s B)) =
        runWith schedule evaluate (fun _ => 0) (fun _ => 0)) ∧
    (∀ s : BlockAllocationStates.Selection V,BlockAllocationStates.Feasible A s →
      (∑ B ∈ A,localValue B (s B)) ≤
        runWith schedule evaluate (fun _ => 0) (fun _ => 0)) := by
  rw [runWith_eq_run schedule localValue evaluate heval _ _ (fun _ => le_rfl)]
  exact run_zero_correct schedule localValue

end UnifiedPSD.BlockFastDP
