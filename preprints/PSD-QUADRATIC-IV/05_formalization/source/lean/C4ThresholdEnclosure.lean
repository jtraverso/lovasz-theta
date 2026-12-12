import C4CriticalBracket
import C4Arithmetic

/-! # The strict rational enclosure of the actual square threshold -/

namespace UnifiedPSD.C4ThresholdEnclosure

open C4Curve C4PoweredCurve C4StrictCurve C4ThresholdContact C4CriticalBracket
open C4Arithmetic C4LogCertificate GraphC4 GraphC4Power GraphPoweredRetention GraphFullThreshold

noncomputable section

theorem arithmetic_F_eq_J (ρ θ : ℝ) : C4Arithmetic.F ρ θ = J ρ 1 θ := by
  simp [C4Arithmetic.F, J, U, V]

theorem D_eq_arithmetic_test (ρ θ : ℝ) :
    D ρ θ = ρ * derivativeTest ρ θ := by
  dsimp [D, derivativeTest]
  ring

/-- The four rational checks in (B.3), combined with the global critical-point
argument, prove a strict gap at every positive ray at the upper endpoint. -/
theorem upper_endpoint_strict_full :
    ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), J rhoPlus 1 x < 1 := by
  apply bracket_gap_implies_strict_full (l := thetaMinus) (u := thetaPlus)
    (by norm_num [rhoPlus])
    (by norm_num [thetaMinus, q2])
    (by norm_num [thetaMinus, thetaPlus, q2, q4])
    (by norm_num [thetaPlus, q4])
  · rw [D_eq_arithmetic_test]
    exact mul_pos (by norm_num [rhoPlus])
      (lt_trans (by norm_num) derivative_left_positive)
  · rw [D_eq_arithmetic_test]
    exact mul_neg_of_pos_of_neg (by norm_num [rhoPlus])
      (lt_trans derivative_right_negative (by norm_num))
  · intro x hx
    rw [← arithmetic_F_eq_J]
    exact upper_box_negative x hx

/-- Proposition B.1, for the genuine least graph exponent. No enclosure or
stationary contact is assumed in the hypotheses. -/
theorem threshold_enclosure {r₀ : ℝ} (hr₀ : 2 < r₀)
    (hl : IsLeast (fullRetentionExponents square) r₀) :
    (2457914286470267 / 1000000000000000 : ℝ) < r₀ ∧
      r₀ < (614478571617567 / 250000000000000 : ℝ) := by
  have hlo : 2 * rhoMinus < r₀ := by
    by_contra hh
    have he := (fullRetentionExponents_mono square hl.1 (le_of_not_gt hh)).2
    have hfeas := (le_kappa_square_iff_ray (2 * rhoMinus) 1
      (by norm_num [rhoMinus]) (by norm_num) le_rfl).mp
      (show 1 ≤ kappa square (2 * rhoMinus) by rw [he])
      thetaWitness (by norm_num [thetaWitness, q0])
    have hob := lower_obstruction
    have hpow : 2 * rhoMinus / 2 = rhoMinus := by ring
    rw [hpow] at hfeas
    change J rhoMinus 1 thetaWitness ≤ 1 at hfeas
    rw [← arithmetic_F_eq_J] at hfeas
    linarith
  have hfull : kappa square (2 * rhoPlus) = 1 := by
    apply le_antisymm (kappa_le_one square _)
    apply (le_kappa_square_iff_ray (2 * rhoPlus) 1
      (by norm_num [rhoPlus]) (by norm_num) le_rfl).mpr
    intro x hx
    have hpow : 2 * rhoPlus / 2 = rhoPlus := by ring
    rw [hpow]
    change J rhoPlus 1 x ≤ 1
    by_cases hx0 : x = 0
    · rw [hx0, J_zero (by norm_num [rhoPlus])]
    · exact (upper_endpoint_strict_full x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩).le
  have hhi : r₀ < 2 * rhoPlus := by
    apply lt_of_le_of_ne (hl.2 ⟨by norm_num [rhoPlus], hfull⟩)
    intro he
    obtain ⟨θ, hθ, hF, _⟩ := threshold_has_contact hr₀ hl
    rw [he] at hF
    have hpow : 2 * rhoPlus / 2 = rhoPlus := by ring
    rw [hpow] at hF
    have hh := upper_endpoint_strict_full θ ⟨hθ.1, hθ.2.le⟩
    linarith
  constructor
  · convert hlo using 1
    norm_num [rhoMinus]
  · convert hhi using 1
    norm_num [rhoPlus]

theorem exists_enclosed_square_threshold :
    ∃ r₀, IsLeast (fullRetentionExponents square) r₀ ∧
      (2457914286470267 / 1000000000000000 : ℝ) < r₀ ∧
      r₀ < (614478571617567 / 250000000000000 : ℝ) := by
  obtain ⟨r₀, hr₀, hl, _⟩ := exists_square_threshold
  exact ⟨r₀, hl, threshold_enclosure hr₀.1 hl⟩

end

end UnifiedPSD.C4ThresholdEnclosure
