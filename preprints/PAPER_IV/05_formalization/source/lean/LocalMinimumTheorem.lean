import LocalMinimumRetention

/-! # Proposition 5.2 on the canonical graph edge set

The displayed marginal formula uses the weighted endpoint degrees. The
underlying law is the exponential local-minimum construction on the positive
support, extended by zero. The same law supplies every Poisson test.
-/

open scoped BigOperators

namespace UnifiedPSD.LocalMinimumTheorem

open GraphPairCapacity GraphPoissonAllocation LocalClockRates LocalClockDegree
open LocalMinimumNonnegative LocalMinimumRetention ActivityCompression

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def exactMarginal (x : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  if 0 < x e then x e /
    (weightedDegree G x (edgeLeft G e) + weightedDegree G x (edgeRight G e) - x e)
  else 0

theorem exactMarginal_eq_raceMarginal (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    exactMarginal G x = raceMarginal G x := by
  funext e
  unfold exactMarginal
  split_ifs with he
  · rw [← raceRate_eq_endpoint_degrees]
    rfl
  · have hz : x e = 0 := le_antisymm (le_of_not_gt he) (hx e)
    simp [raceMarginal, hz]

/-- Equation (5.4), with normalization, matching support, exact marginals
and the all-activity Poisson inequality packaged in one finite law. -/
def localMinimumExactLaw (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    PoissonRankTwo.FinitePoissonLaw (fun s : MatchingState G => s.val) (exactMarginal G x) := by
  rw [exactMarginal_eq_raceMarginal G x hx]
  exact localMinimumLaw G x hx

theorem exactMarginal_downward (x z : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hz : ∀ e, 0 ≤ z e) (hzp : ∀ e, z e ≤ exactMarginal G x e) :
    PoissonAdmissible G z := by
  apply poissonAdmissible_below_marginals G x z hx hz
  simpa only [exactMarginal_eq_raceMarginal G x hx] using hzp

theorem maximumRaceRate_eq_sup (x : G.edgeSet → ℝ) (h : (positiveSupport x).Nonempty) :
    maximumRaceRate G x = (positiveSupport x).sup' h (raceRate G x) := by
  simp [maximumRaceRate, h]

theorem instanceRetention_eq_one_of_max_le_one (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hmax : maximumRaceRate G x ≤ 1) : instanceRetention G x = 1 := by
  unfold instanceRetention
  split_ifs with h
  · have hp := maximumRaceRate_pos G x hx h
    have hi := one_div_le_one_div_of_le hp hmax
    have hi' : 1 ≤ (maximumRaceRate G x)⁻¹ := by simpa using hi
    exact min_eq_left hi'
  · rfl

theorem full_retention_of_max_rate_le_one (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hmax : maximumRaceRate G x ≤ 1) : PoissonAdmissible G x := by
  have hh := poissonAdmissible_instanceRetention G x hx
  simpa only [instanceRetention_eq_one_of_max_le_one G x hx hmax, one_mul] using hh

/-- The law, instance factor and degree-budget improvements are simultaneous. -/
theorem local_minimum_law_and_instance (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    Nonempty (PoissonRankTwo.FinitePoissonLaw (fun s : MatchingState G => s.val) (exactMarginal G x)) ∧
      PoissonAdmissible G (fun e => instanceRetention G x * x e) ∧
      (∀ _hb : ∀ v, weightedDegree G x v ≤ 1,
        1 / 2 ≤ instanceRetention G x ∧
        ∀ e, x e / (2 - x e) ≤ exactMarginal G x e) := by
  refine ⟨⟨localMinimumExactLaw G x hx⟩, poissonAdmissible_instanceRetention G x hx, ?_⟩
  intro hb
  refine ⟨instanceRetention_ge_half G x hx hb, ?_⟩
  intro e
  rw [exactMarginal_eq_raceMarginal G x hx]
  exact marginal_ge_budget_ratio G x hx hb e

end

end UnifiedPSD.LocalMinimumTheorem
