module
public import Poisson.FinalMinimax
@[expose] public section
namespace PoissonRoute

/-- Hit polynomial on a perfect test for the last two matching sizes in K_(2r).
The coefficient interpolates linearly in expected matching size. -/
noncomputable def generalLayerRay (r : ℕ) (m t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), t^j * ((r.choose j : ℝ) *
    (1-(j:ℝ)*((r:ℝ)-m)/r) / ∏ i ∈ Finset.range j, blockProfile 2 r i)

end PoissonRoute
