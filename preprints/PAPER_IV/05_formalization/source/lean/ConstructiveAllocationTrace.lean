import ConstructiveAllocationDP
import AllocationExecutionArithmetic

/-! # The execution trace of constructive selected-set recovery

This trace records exactly the local scores and updated attachment messages
used by `runRecover`. Its equality with the mathematical recurrence trace
is proved from the checked local selector contracts.
-/

open scoped BigOperators
namespace UnifiedPSD.ConstructiveAllocationTrace
open ConstructiveAllocationDP BlockAllocationDP BlockLeafMessages AllocationMessages

variable {V : Type*} [Fintype V] [DecidableEq V]

def trace : {A : Finset (Finset V)} → Schedule A →
    (Finset V → Finset V → ℚ) → Selector V →
    (V → ℚ) → (V → ℚ) → List ℚ
  | _,.nil,_,_,F0,_ => [∑ v,F0 v]
  | _,.cons B p _ hp _ tail,localValue,select,F0,F1 =>
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    g0 :: g1 :: H0 p :: H1 p :: trace tail localValue select H0 H1

theorem trace_eq {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (hselect : SelectorCorrect A localValue select)
    (F0 F1 : V → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    trace schedule localValue select F0 F1 =
      AllocationExecutionBounds.trace schedule localValue F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil => rfl
  | @cons A B p hB hp hb tail ih =>
    have hs0 := hselect B hB p hp false F0 F1 hfree
    have hs1 := hselect B hB p hp true F0 F1 hfree
    have hrest : SelectorCorrect (A.erase B) localValue select :=
      fun C hC => hselect C (Finset.mem_of_mem_erase hC)
    simp only [trace,AllocationExecutionBounds.trace,hs0.2,hs1.2]
    rw [ih hrest _ _ (update_free_ge_busy B p F0 F1 _ _ hfree)]

theorem runRecover_value_mem_trace {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V) (F0 F1 : V → ℚ) :
    (runRecover schedule localValue select F0 F1).1 ∈ trace schedule localValue select F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil => simp only [runRecover,trace,List.mem_singleton]
  | cons B p hB hp hb tail ih =>
    simp only [runRecover,trace,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (ih _ _))))

end UnifiedPSD.ConstructiveAllocationTrace
