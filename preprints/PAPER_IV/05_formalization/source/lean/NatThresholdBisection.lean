import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

/-! Executable bisection for a natural threshold.

The lower endpoint is accepted and the upper endpoint is rejected. Each
recursive step evaluates the predicate once and halves the interval. The
returned counter is the number of predicate calls, bounded by the ceiling
of the base-two logarithm of the initial interval length. -/

namespace UnifiedPSD.NatThresholdBisection

/-- Search a half-open interval. The second component counts predicate calls. -/
def search (test : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if lo + 1 < hi then
    let mid := lo + (hi - lo) / 2
    if test mid then
      let child := search test mid hi
      (child.1, child.2 + 1)
    else
      let child := search test lo mid
      (child.1, child.2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals omega

/-- The accepted/rejected endpoint invariant is preserved all the way to
two adjacent integers. Monotonicity is not needed for this invariant. -/
theorem search_boundary (test : ℕ → Bool) (lo hi : ℕ)
    (hlt : lo < hi) (hlo : test lo = true) (hhi : test hi = false) :
    lo ≤ (search test lo hi).1 ∧ (search test lo hi).1 < hi ∧
      test (search test lo hi).1 = true ∧
      test ((search test lo hi).1 + 1) = false := by
  by_cases hstep : lo + 1 < hi
  · let mid := lo + (hi - lo) / 2
    have hlom : lo < mid := by dsimp [mid]; omega
    have hmhi : mid < hi := by dsimp [mid]; omega
    by_cases hm : test mid = true
    · have hc := search_boundary test mid hi hmhi hm hhi
      rw [search]
      simp only [hstep, ite_true, show lo + (hi - lo) / 2 = mid from rfl, hm]
      exact ⟨hlom.le.trans hc.1, hc.2.1, hc.2.2⟩
    · have hmf : test mid = false := Bool.eq_false_iff.mpr hm
      have hc := search_boundary test lo mid hlom hlo hmf
      rw [search]
      simp only [hstep, ite_true, show lo + (hi - lo) / 2 = mid from rfl, hmf,
        Bool.false_eq_true, ite_false]
      exact ⟨hc.1, hc.2.1.trans hmhi, hc.2.2⟩
  · have hnext : hi = lo + 1 := by omega
    rw [search]
    simp only [hstep, ite_false]
    exact ⟨le_rfl, hlt, hlo, hnext ▸ hhi⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- A literal bound for the counter returned by the program; it also
covers empty and singleton intervals. -/
theorem search_queries (test : ℕ → Bool) (lo hi : ℕ) :
    (search test lo hi).2 ≤ Nat.clog 2 (hi - lo) := by
  by_cases hstep : lo + 1 < hi
  · let mid := lo + (hi - lo) / 2
    have hd : 1 < hi - lo := by omega
    have hhalf : Nat.clog 2 (hi - lo) =
        Nat.clog 2 ((hi - lo + 2 - 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by omega) hd
    by_cases hm : test mid = true
    · have hc := search_queries test mid hi
      have hs : hi - mid ≤ (hi - lo + 2 - 1) / 2 := by dsimp [mid]; omega
      have hb := Nat.clog_mono_right 2 hs
      rw [search]
      simp only [hstep, ite_true, show lo + (hi - lo) / 2 = mid from rfl, hm]
      omega
    · have hmf : test mid = false := Bool.eq_false_iff.mpr hm
      have hc := search_queries test lo mid
      have hs : mid - lo ≤ (hi - lo + 2 - 1) / 2 := by dsimp [mid]; omega
      have hb := Nat.clog_mono_right 2 hs
      rw [search]
      simp only [hstep, ite_true, show lo + (hi - lo) / 2 = mid from rfl, hmf,
        Bool.false_eq_true, ite_false]
      omega
  · rw [search]
    simp only [hstep, ite_false]
    exact Nat.zero_le _
termination_by hi - lo
decreasing_by all_goals omega

/-- A downward-closed predicate has exactly the threshold returned by
the program. The caller supplies only the two endpoint facts. -/
theorem search_threshold (test : ℕ → Bool) (lo hi : ℕ)
    (hlt : lo < hi) (hlo : test lo = true) (hhi : test hi = false)
    (hdown : ∀ a b, a ≤ b → test b = true → test a = true) (k : ℕ) :
    test k = true ↔ k ≤ (search test lo hi).1 := by
  have hb := search_boundary test lo hi hlt hlo hhi
  constructor
  · intro hk
    by_contra hn
    have hn' : (search test lo hi).1 + 1 ≤ k := by omega
    have hc := hdown _ _ hn' hk
    rw [hb.2.2.2] at hc
    contradiction
  · intro hk
    exact hdown _ _ hk hb.2.2.1

end UnifiedPSD.NatThresholdBisection
