module
public import Poisson.GeneralMassEquivalence
public import Poisson.GeneralMassThreshold

@[expose] public section
namespace PoissonRoute

/-- Global optimum over arbitrary finite laws with matching samples, common
perfect-test means, and the Poisson comparison at their actual marginals. -/
theorem general_common_mean_optimum {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Ioo ((r:ℝ)-1) (r:ℝ), IsGreatest {m : ℝ | GeneralAdmitsMass r m} θ := by
  obtain ⟨θ,hθ,hc⟩ := general_mass_threshold_interior hr
  have bridge (m : ℝ) (hm : m ∈ Set.Icc ((r:ℝ)-1) (r:ℝ)) :
      GeneralAdmitsMass r m ↔ m ≤ θ :=
    (general_common_mean_mass_iff hr hm.1 hm.2).trans (hc m hm)
  refine ⟨θ,hθ,⟨(bridge θ ⟨hθ.1.le,hθ.2.le⟩).2 le_rfl, ?_⟩⟩
  intro m hm
  by_cases hlow : (r:ℝ)-1 ≤ m
  · exact (bridge m ⟨hlow,general_mass_le_rank hm⟩).1 hm
  · exact (le_of_not_ge hlow).trans hθ.1.le

end PoissonRoute
