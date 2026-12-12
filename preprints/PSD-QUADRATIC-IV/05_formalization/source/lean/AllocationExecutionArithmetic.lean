import AllocationExecutionBounds

/-! # The execution trace introduces no new denominator -/

open scoped BigOperators

namespace UnifiedPSD.AllocationExecutionArithmetic

open AllocationMessages AllocationMessageArithmetic BlockLeafMessages BlockAllocationDP
open CommonDenominatorBounds AllocationExecutionBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem update_scaled (D : ℕ) (B : Finset V) (p : V) (F0 F1 : V → ℚ) (g0 g1 : ℚ)
    (h0 : ∀ v,ScaledIntegral D (F0 v)) (h1 : ∀ v,ScaledIntegral D (F1 v))
    (hg0 : ScaledIntegral D g0) (hg1 : ScaledIntegral D g1) :
    (∀ v,ScaledIntegral D (updateFree B p F0 F1 g0 g1 v)) ∧
    (∀ v,ScaledIntegral D (updateBusy B p F1 g0 v)) := by
  constructor
  · intro v
    unfold updateFree
    split_ifs
    · exact ((h0 p).add hg0).max ((h1 p).add hg1)
    · exact ScaledIntegral.zero D
    · exact h0 v
  · intro v
    unfold updateBusy
    split_ifs
    · exact (h1 p).add hg0
    · exact ScaledIntegral.zero D
    · exact h1 v

theorem trace_scaled (D : ℕ) {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ A,∀ S ⊆ B,ScaledIntegral D (localValue B S))
    (F0 F1 : V → ℚ) (h0 : ∀ v,ScaledIntegral D (F0 v))
    (h1 : ∀ v,ScaledIntegral D (F1 v)) :
    ∀ q ∈ trace schedule localValue F0 F1,ScaledIntegral D q := by
  induction schedule generalizing F0 F1 with
  | nil =>
    intro q hq
    have he : q = ∑ v,F0 v := by simpa [trace] using hq
    rw [he]
    exact scaledIntegral_sum Finset.univ D F0 (fun v _ => h0 v)
  | cons B p hB hp hb tail ih =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    have hg (t : Bool) : ScaledIntegral D (blockMessage B p hp t (localValue B) F0 F1) :=
      blockMessage_scaled D B p hp t (localValue B) F0 F1
        (fun S hS => hlocal B hB S (mem_blockStates.mp hS).1)
        (fun v _ => h0 v) (fun v _ => h1 v)
    have hH := update_scaled D B p F0 F1 g0 g1 h0 h1 (hg false) (hg true)
    have ht := ih (fun C hC => hlocal C (Finset.mem_of_mem_erase hC)) H0 H1 hH.1 hH.2
    intro q hq
    change q ∈ g0 :: g1 :: H0 p :: H1 p :: trace tail localValue H0 H1 at hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | hq
    · exact hg false
    · exact hg true
    · exact hH.1 p
    · exact hH.2 p
    · exact ht q hq

theorem run_scaled (D : ℕ) {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ A,∀ S ⊆ B,ScaledIntegral D (localValue B S))
    (F0 F1 : V → ℚ) (h0 : ∀ v,ScaledIntegral D (F0 v))
    (h1 : ∀ v,ScaledIntegral D (F1 v)) :
    ScaledIntegral D (run schedule localValue F0 F1) := by
  induction schedule generalizing F0 F1 with
  | nil => exact scaledIntegral_sum Finset.univ D F0 (fun v _ => h0 v)
  | cons B p hB hp hb tail ih =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    have hg (t : Bool) : ScaledIntegral D (blockMessage B p hp t (localValue B) F0 F1) :=
      blockMessage_scaled D B p hp t (localValue B) F0 F1
        (fun S hS => hlocal B hB S (mem_blockStates.mp hS).1)
        (fun v _ => h0 v) (fun v _ => h1 v)
    have hH := update_scaled D B p F0 F1 g0 g1 h0 h1 (hg false) (hg true)
    exact ih (fun C hC => hlocal C (Finset.mem_of_mem_erase hC)) _ _ hH.1 hH.2

end UnifiedPSD.AllocationExecutionArithmetic
