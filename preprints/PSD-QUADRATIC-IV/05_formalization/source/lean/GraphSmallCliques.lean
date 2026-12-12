import GraphEvenClique
import GraphOddClique
import Poisson.FourMass

/-! Closed radical value for the four-vertex clique. -/

namespace UnifiedPSD.GraphSmallCliques

open GraphEvenClique GraphPoweredRetention PoissonRoute

noncomputable section

theorem generalLayerRay_two (m t : ℝ) :
    generalLayerRay 2 m t = 1 + m * t / 3 + (m - 1) * t ^ 2 / 3 := by
  norm_num [generalLayerRay, blockProfile, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.choose]
  ring

theorem theta_two : theta 2 (by decide) = 3 - Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs₀ := Real.sqrt_nonneg (3 : ℝ)
  have hc : (3 - Real.sqrt 3 : ℝ) ∈ Set.Icc 1 2 := by
    constructor <;> nlinarith
  have hθ := theta_spec 2 (by decide)
  have hθ₁ : 1 ≤ theta 2 (by decide) := by have hh := hθ.1.1; norm_num at hh; linarith
  have hθ₂ : theta 2 (by decide) ≤ 2 := by simpa using hθ.1.2.le
  apply le_antisymm
  · have hray := (general_common_mean_mass_iff (by decide : 2 ≤ 2) (by norm_num; exact hθ₁) hθ₂).mp hθ.2.1
    apply (four_layer_optimal_mass hθ₁ hθ₂).1.mp
    intro t ht
    simpa only [generalLayerRay_two, Nat.cast_ofNat, show (2 * (2 : ℝ) - 1) = 3 by norm_num]
      using hray t ht
  · apply hθ.2.2
    apply (general_common_mean_mass_iff (by decide : 2 ≤ 2) (by norm_num; exact hc.1) hc.2).mpr
    intro t ht
    simpa only [generalLayerRay_two, Nat.cast_ofNat, show (2 * (2 : ℝ) - 1) = 3 by norm_num]
      using (four_layer_optimal_mass hc.1 hc.2).1.mpr le_rfl t ht

/-- Equation (5.8), for every nonnegative exponent and all PSD inputs. -/
theorem kappa_K4 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 4)) r = (3 - Real.sqrt 3) / 6 := by
  have h := kappa_even 2 (by decide) r hr
  norm_num [theta_two] at h ⊢
  exact h


theorem kappa_K5 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 5)) r = 1 / 5 := by
  have h := GraphOddClique.kappa_odd 3 (by decide) r hr
  norm_num at h
  exact h

end

end UnifiedPSD.GraphSmallCliques
