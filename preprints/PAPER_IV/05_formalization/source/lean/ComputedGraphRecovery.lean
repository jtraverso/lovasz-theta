import ConstructiveAllocationDP
import ConcreteBookState
import SortedGraphMatching

/-! # Graph-derived selected-set recovery with concrete local selectors

The graph determines its blocks, hubs, schedule, and both local state
selectors. A rational book value table is still supplied explicitly; its
concrete graph transport is a separate implementation boundary.
-/

open scoped BigOperators

namespace UnifiedPSD.ComputedGraphRecovery

open ConstructiveAllocationDP BlockAllocationDP BlockAllocationStates
open GraphClassAlgorithm GraphComputedFastDP ComputableLocalModel
open ComputableBlockEnumeration GraphSelectedValue GraphAllocationDP
open GraphRationality FiniteBlockDecomposition

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def select (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) : Selector (Fin n) :=
  fun B p _ t F0 F1 =>
    if hB : B ∈ computedBlocks G Finset.univ then
      match selectModel G B (permitted_of_input G hG hB) with
      | .book a b _ => ConcreteBookState.selectState a b B p t (localValue B) F0 F1
      | .triangleFree _ => SortedGraphMatching.selectState G w B p t F0 F1
    else ∅

theorem select_correct (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    SelectorCorrect (blocks G Finset.univ) localValue (select G w hG localValue) := by
  intro B hB p hp t F0 F1 hfree
  have hBc : B ∈ computedBlocks G Finset.univ := by rwa [computedBlocks_eq]
  simp only [select,dite_eq_left hBc]
  cases selectModel G B (permitted_of_input G hG hBc) with
  | book a b hb =>
    have h := ConcreteBookState.selectState_correct G (fun e => (w e : ℝ))
      hb hp t (localValue B) F0 F1 (hlocal B hB) hfree
    exact ⟨h.1,h.2.2.symm⟩
  | triangleFree ht =>
    exact ⟨SortedGraphMatching.selectState_mem G w B p hp t F0 F1,
      (SortedGraphMatching.selectState_correct G w ht p hp t (localValue B)
        F0 F1 (hlocal B hB) hfree).symm⟩

def recover (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) : ℚ × Selection (Fin n) :=
  runRecover (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
    localValue (select G w hG localValue)
    (fun _ => 0) (fun _ => 0)

theorem runRecover_cast {A A' : Finset (Finset (Fin n))} (h : A = A')
    (schedule : Schedule A) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (select : Selector (Fin n)) (F0 F1 : Fin n → ℚ) :
    runRecover (h ▸ schedule) localValue select F0 F1 =
      runRecover schedule localValue select F0 F1 := by
  cases h
  rfl

theorem recover_correct (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    Feasible (blocks G Finset.univ) (recover G w hG localValue).2 ∧
    (∑ B ∈ blocks G Finset.univ,localValue B ((recover G w hG localValue).2 B)) =
      (recover G w hG localValue).1 ∧
    phi G (fun e => (w e : ℝ)) = ((recover G w hG localValue).1 : ℝ) := by
  have h := runRecover_zero_correct (canonicalSchedule G) localValue
    (select G w hG localValue) (select_correct G w hG localValue hlocal)
  have heq : runRecover (canonicalSchedule G) localValue (select G w hG localValue)
      (fun _ => 0) (fun _ => 0) = recover G w hG localValue :=
    runRecover_cast (computedBlocks_eq G Finset.univ)
      (ComputableBlockSchedule.scheduleFromGraph G Finset.univ) _ _ _ _
  rw [heq] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [phi_eq_run G (fun e => (w e : ℝ)) (canonicalSchedule G) localValue hlocal]
  exact congrArg (fun q : ℚ => (q : ℝ)) h.2.2.1.symm

def checkedRecover (w : G.edgeSet → ℚ)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) :
    Option (ℚ × Selection (Fin n)) :=
  if hG : classTest G = true then some (recover G w hG localValue) else none

theorem checkedRecover_isSome (w : G.edgeSet → ℚ)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) :
    (checkedRecover G w localValue).isSome = classTest G := by
  unfold checkedRecover
  split_ifs with hG
  · simp only [Option.isSome_some,hG]
  · simp only [Option.isSome_none]
    exact (Bool.eq_false_iff.mpr hG).symm

end UnifiedPSD.ComputedGraphRecovery
