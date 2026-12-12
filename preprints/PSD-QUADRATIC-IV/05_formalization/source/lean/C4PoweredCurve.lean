import C4Curve
import GraphC4Power

/-!
# The exact square retention curve as an attained compact maximum

The scalar root formula is connected to the actual graph retention
constant by the proved characterization over all supported matrices.
-/

namespace UnifiedPSD.C4PoweredCurve

open C4Curve GraphC4 GraphC4Power GraphPoweredRetention

noncomputable section

def maxDenom (ρ : ℝ) : ℝ := sSup (rayDenom ρ '' Set.Icc 0 (1 / 2))
def scalarRetention (ρ : ℝ) : ℝ := 2 / maxDenom ρ

theorem continuous_rayDenom {ρ : ℝ} (hρ : 1 ≤ ρ) : Continuous (rayDenom ρ) := by
  have h : Continuous (fun θ : ℝ => rayDenom (max ρ 1) θ) :=
    continuous_rayDenom_clamped.comp
      (show Continuous (fun θ : ℝ => (ρ, θ)) from continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def, max_eq_left hρ] using h

theorem maxDenom_attained {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (1 / 2), maxDenom ρ = rayDenom ρ θ := by
  exact isCompact_Icc.exists_sSup_image_eq ⟨0, by norm_num⟩
    (continuous_rayDenom hρ).continuousOn

theorem rayDenom_le_max {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    rayDenom ρ θ ≤ maxDenom ρ :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_rayDenom hρ).continuousOn)
    ⟨θ, hθ, rfl⟩

theorem maxDenom_ge_two {ρ : ℝ} (hρ : 1 ≤ ρ) : 2 ≤ maxDenom ρ := by
  have h := rayDenom_le_max hρ (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
  rwa [rayDenom_zero (by linarith : ρ ≠ 0)] at h

theorem scalarRetention_pos {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 < scalarRetention ρ :=
  div_pos (by norm_num) (by linarith [maxDenom_ge_two hρ])

theorem scalarRetention_le_one {ρ : ℝ} (hρ : 1 ≤ ρ) : scalarRetention ρ ≤ 1 := by
  exact (div_le_one (by linarith [maxDenom_ge_two hρ])).mpr (maxDenom_ge_two hρ)

theorem scalarRetention_le_rayTau {ρ θ : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) : scalarRetention ρ ≤ rayTau ρ θ :=
  div_le_div_of_nonneg_left (by norm_num) (rayDenom_pos hρ hθ) (rayDenom_le_max hρ hθ)

theorem ray_condition_iff {ρ t : ℝ} (hρ : 1 ≤ ρ) (ht : t ∈ Set.Icc 0 1) :
    (∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), J ρ t θ ≤ 1) ↔ t ≤ scalarRetention ρ := by
  constructor
  · intro h
    obtain ⟨θ, hθ, he⟩ := maxDenom_attained hρ
    have hh := (J_le_one_iff_factor_le_rayTau hρ hθ ht).mp (h θ hθ)
    simpa only [scalarRetention, rayTau, he] using hh
  · intro h θ hθ
    exact (J_le_one_iff_factor_le_rayTau hρ hθ ht).mpr
      (h.trans (scalarRetention_le_rayTau hρ hθ))

/-- Formula (4.6), as an equality for κ of the actual square graph. -/
theorem kappa_square_eq_two_div_max (r : ℝ) (hr : 2 ≤ r) :
    kappa square r = 2 / sSup (rayDenom (r / 2) '' Set.Icc 0 (1 / 2)) := by
  have hρ : 1 ≤ r / 2 := by linarith
  have hf := le_kappa_square_iff_ray r (kappa square r) hr
    (kappa_nonneg square r) (kappa_le_one square r)
  have hfeas : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), J (r / 2) (kappa square r) θ ≤ 1 :=
    hf.mp le_rfl
  apply le_antisymm
  · exact (ray_condition_iff hρ ⟨kappa_nonneg square r, kappa_le_one square r⟩).mp hfeas
  · apply (le_kappa_square_iff_ray r (scalarRetention (r / 2)) hr
      (scalarRetention_pos hρ).le (scalarRetention_le_one hρ)).mpr
    exact (ray_condition_iff hρ ⟨(scalarRetention_pos hρ).le, scalarRetention_le_one hρ⟩).mpr le_rfl

theorem continuous_maxDenom_clamped : Continuous (fun ρ : ℝ => maxDenom (max ρ 1)) :=
  isCompact_Icc.continuous_sSup continuous_rayDenom_clamped

theorem continuous_scalarRetention_clamped :
    Continuous (fun ρ : ℝ => scalarRetention (max ρ 1)) := by
  apply continuous_const.div continuous_maxDenom_clamped
  intro ρ
  have h := maxDenom_ge_two (le_max_right ρ (1 : ℝ))
  linarith

/-- Continuity of the graph retention curve on the entire exponent domain. -/
theorem continuousOn_kappa_square : ContinuousOn (kappa square) (Set.Ici (2 : ℝ)) := by
  have h : Continuous (fun r : ℝ => scalarRetention (max (r / 2) 1)) :=
    continuous_scalarRetention_clamped.comp (continuous_id.div_const 2)
  apply h.continuousOn.congr
  intro r hr
  change 2 ≤ r at hr
  change kappa square r = scalarRetention (max (r / 2) 1)
  rw [max_eq_left (by linarith : 1 ≤ r / 2)]
  exact kappa_square_eq_two_div_max r hr

end

end UnifiedPSD.C4PoweredCurve
