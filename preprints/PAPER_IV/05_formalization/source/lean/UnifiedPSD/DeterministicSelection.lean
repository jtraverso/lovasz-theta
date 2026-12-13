import UnifiedPSD.BlockComposition
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic selection from the same finite budget law

This is the deterministic half of the common finite-probability argument:
some configuration attains at least the average of any real-valued score.
The objective coefficients may have either sign. The application to sparse
PSD matrices still needs the concrete block assignment representation.
-/

open scoped BigOperators

namespace UnifiedPSD.DeterministicSelection

theorem exists_score_ge_average {Ω : Type*} [Fintype Ω]
    (p score : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    ∃ ω, (∑ x, p x * score x) ≤ score ω := by
  classical
  have hne : (Finset.univ : Finset Ω).Nonempty := by
    by_contra hn
    have hempty : (Finset.univ : Finset Ω) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [hempty, Finset.sum_empty] at hprob
    norm_num at hprob
  obtain ⟨ω, _, hmax⟩ := Finset.exists_max_image Finset.univ score hne
  refine ⟨ω, ?_⟩
  calc
    (∑ x, p x * score x) ≤ ∑ x, p x * score ω := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hmax x hx) (hp x)
    _ = (∑ x, p x) * score ω := (Finset.sum_mul ..).symm
    _ = score ω := by rw [hprob, one_mul]

/-- Applying the average-selection lemma to a signed linear objective needs
no coordinatewise positivity of either the vector or the objective. -/
theorem exists_linear_objective_ge_barycenter {Ω E : Type*}
    [Fintype Ω] [Fintype E]
    (p : Ω → ℝ) (X : Ω → E → ℝ) (w : E → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    ∃ ω, (∑ e, w e * (∑ x, p x * X x e)) ≤ ∑ e, w e * X ω e := by
  obtain ⟨ω, hw⟩ := exists_score_ge_average p (fun x => ∑ e, w e * X x e) hp hprob
  refine ⟨ω, ?_⟩
  have hid : (∑ e, w e * (∑ x, p x * X x e)) =
      ∑ x, p x * (∑ e, w e * X x e) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hid]
  exact hw

end UnifiedPSD.DeterministicSelection
