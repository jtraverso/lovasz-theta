import C4Maximizer

/-! # The attained and unique interior threshold contact of the square -/

namespace UnifiedPSD.C4ThresholdContact

open C4Curve C4PoweredCurve C4StrictCurve C4Critical C4Maximizer
open GraphC4 GraphC4Power GraphPoweredRetention GraphFullThreshold

noncomputable section

/-- The first full-retention exponent has an interior stationary contact.
The endpoint zero is excluded uniformly, rather than by a numerical search. -/
theorem threshold_has_contact {r₀ : ℝ} (hr₀ : 2 < r₀)
    (hl : IsLeast (fullRetentionExponents square) r₀) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      J (r₀ / 2) 1 θ = 1 ∧ deriv (J (r₀ / 2) 1) θ = 0 := by
  let ρ₀ := r₀ / 2
  have hρ₀ : 1 < ρ₀ := by dsimp [ρ₀]; linarith
  have hfull : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), J ρ₀ 1 θ ≤ 1 := by
    apply (le_kappa_square_iff_ray r₀ 1 hr₀.le (by norm_num) le_rfl).mp
    rw [hl.1.2]
  have hcontact : ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2), J ρ₀ 1 θ = 1 := by
    by_contra hh
    push Not at hh
    let a := (ρ₀ + 1) / 2
    have ha : 1 < a := by dsimp [a]; linarith
    have haρ : a < ρ₀ := by dsimp [a]; linarith
    obtain ⟨ε, hε, hgap⟩ := uniform_near_zero_gap ha
    let M : ℝ → ℝ := fun ρ => sSup ((J (max ρ 1) 1) '' Set.Icc ε (1 / 2))
    have hMcont : Continuous M := isCompact_Icc.continuous_sSup (continuous_J_clamped 1)
    have hM₀ : M ρ₀ < 1 := by
      obtain ⟨θ, hθ, hmax⟩ := isCompact_Icc.exists_sSup_image_eq
        (show (Set.Icc ε (1 / 2 : ℝ)).Nonempty from ⟨ε, ⟨le_rfl, hε.2.le⟩⟩)
        (continuous_J (t := (1 : ℝ)) (by linarith : 0 ≤ ρ₀)).continuousOn
      have hlt : J ρ₀ 1 θ < 1 := by
        by_cases he : θ = 1 / 2
        · rw [he]
          exact J_half_lt_one hρ₀
        · exact lt_of_le_of_ne (hfull θ ⟨hε.1.le.trans hθ.1, hθ.2⟩)
            (hh θ ⟨hε.1.trans_le hθ.1, lt_of_le_of_ne hθ.2 he⟩)
      dsimp [M]
      rw [max_eq_left hρ₀.le, hmax]
      exact hlt
    have hN : {ρ | M ρ < 1} ∈ nhds ρ₀ :=
      hMcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hM₀)
    obtain ⟨l, u, ⟨hlρ, hρu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
    obtain ⟨ρ, hρlow, hρhigh⟩ := exists_between (max_lt hlρ haρ)
    have haρ' : a < ρ := (le_max_right l a).trans_lt hρlow
    have hρ : 1 < ρ := ha.trans haρ'
    have hMρ : M ρ < 1 := hsub ⟨(le_max_left l a).trans_lt hρlow, hρhigh.trans hρu⟩
    have hfull' : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2), J ρ 1 θ ≤ 1 := by
      intro θ hθ
      by_cases hz : θ = 0
      · rw [hz, J_zero (by linarith : ρ ≠ 0)]
      by_cases hsmall : θ ≤ ε
      · exact (hgap ρ haρ'.le θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hz), hsmall⟩).le
      · have hb : J ρ 1 θ ≤ M ρ := by
          dsimp [M]
          rw [max_eq_left hρ.le]
          exact le_csSup
            (isCompact_Icc.bddAbove_image (continuous_J (t := (1 : ℝ)) (by linarith : 0 ≤ ρ)).continuousOn)
            ⟨θ, ⟨(lt_of_not_ge hsmall).le, hθ.2⟩, rfl⟩
        exact (hb.trans_lt hMρ).le
    have hr : 2 ≤ 2 * ρ := by linarith
    have hk : kappa square (2 * ρ) = 1 := by
      apply le_antisymm (kappa_le_one square _)
      apply (le_kappa_square_iff_ray (2 * ρ) 1 hr (by norm_num) le_rfl).mpr
      simpa only [J, U, V, mul_div_cancel_left₀ ρ (by norm_num : (2 : ℝ) ≠ 0)] using hfull'
    have hlower := hl.2 ⟨hr, hk⟩
    dsimp [ρ₀] at hρhigh
    linarith
  obtain ⟨θ, hθ, he⟩ := hcontact
  refine ⟨θ, hθ, he, ?_⟩
  have hm : IsMaxOn (J ρ₀ 1) (Set.Icc 0 (1 / 2)) θ := by
    intro x hx
    change J ρ₀ 1 x ≤ J ρ₀ 1 θ
    rw [he]
    exact hfull x hx
  exact (hm.isLocalMax (Icc_mem_nhds hθ.1 hθ.2)).deriv_eq_zero

/-- Any stationary contact in the theorem's parameter domain is the first
full-retention exponent and its unique interior contact point. -/
theorem threshold_contact_unique {r₀ θ₀ ρ θ : ℝ} (hr₀ : 2 < r₀)
    (hl : IsLeast (fullRetentionExponents square) r₀)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 (1 / 2)) (hF₀ : J (r₀ / 2) 1 θ₀ = 1)
    (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Ioo 0 (1 / 2))
    (hF : J ρ 1 θ = 1) (hd : deriv (J ρ 1) θ = 0) :
    ρ = r₀ / 2 ∧ θ = θ₀ := by
  have hρgt : 1 < ρ := by
    apply lt_of_le_of_ne hρ
    intro he
    rw [← he] at hF
    simp only [J, U, V, Real.rpow_one, one_mul, one_pow] at hF
    have hp : 0 < θ * (1 - 2 * θ) := mul_pos hθ.1 (by linarith [hθ.2])
    nlinarith
  have hf := critical_contact_implies_full hρgt hθ hF hd
  have hr : 2 ≤ 2 * ρ := by linarith
  have hk : kappa square (2 * ρ) = 1 := by
    apply le_antisymm (kappa_le_one square _)
    apply (le_kappa_square_iff_ray (2 * ρ) 1 hr (by norm_num) le_rfl).mpr
    simpa only [J, U, V, mul_div_cancel_left₀ ρ (by norm_num : (2 : ℝ) ≠ 0)] using hf
  have hρlower : r₀ / 2 ≤ ρ := by have hh := hl.2 ⟨hr, hk⟩; linarith
  have hf₀ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), J (r₀ / 2) 1 x ≤ 1 := by
    apply (le_kappa_square_iff_ray r₀ 1 hr₀.le (by norm_num) le_rfl).mp
    rw [hl.1.2]
  have he : ρ = r₀ / 2 := by
    apply le_antisymm _ hρlower
    by_contra hh
    have hh' : r₀ / 2 < ρ := lt_of_not_ge hh
    have hs := J_strictAnti_exponent (by linarith : 1 ≤ r₀ / 2) hh'
      (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num) ⟨hθ.1, hθ.2.le⟩
    have hb := hf₀ θ ⟨hθ.1.le, hθ.2.le⟩
    rw [hF] at hs
    linarith
  refine ⟨he, ?_⟩
  have hm : IsMaxOn (J ρ 1) (Set.Icc 0 (1 / 2)) θ := by
    intro x hx
    change J ρ 1 x ≤ J ρ 1 θ
    rw [hF]
    exact hf x hx
  have hm₀ : IsMaxOn (J ρ 1) (Set.Icc 0 (1 / 2)) θ₀ := by
    rw [he]
    intro x hx
    change J (r₀ / 2) 1 x ≤ J (r₀ / 2) 1 θ₀
    rw [hF₀]
    exact hf₀ x hx
  exact interior_global_max_unique hρ (by norm_num) hθ hθ₀ hm hm₀

def thresholdEquations (ρ θ : ℝ) : Prop :=
  (1 - θ) ^ ρ + 2 * θ ^ ρ - 2 * θ ^ (2 * ρ) = 1 ∧
  (1 - θ) ^ (ρ - 1) = 2 * θ ^ (ρ - 1) * (1 - 2 * θ ^ ρ)

theorem thresholdEquations_iff {ρ θ : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    thresholdEquations ρ θ ↔ J ρ 1 θ = 1 ∧ deriv (J ρ 1) θ = 0 := by
  have hp : θ ^ (2 * ρ) = (θ ^ ρ) ^ (2 : ℕ) := by
    rw [mul_comm (2 : ℝ) ρ, Real.rpow_mul hθ.1.le, Real.rpow_two]
  rw [(hasDerivAt_J hθ).deriv]
  dsimp [thresholdEquations, J, U, V]
  rw [hp]
  simp only [one_mul, one_pow, mul_one]
  constructor
  · rintro ⟨hF, hd⟩
    refine ⟨hF, ?_⟩
    rw [hd]
    ring
  · rintro ⟨hF, hd⟩
    refine ⟨hF, ?_⟩
    have he := (mul_eq_zero.mp hd).resolve_left (by linarith : ρ ≠ 0)
    linarith

/-- The literal system (4.8) has exactly one solution in its stated domain. -/
theorem exists_unique_threshold_solution :
    ∃! p : ℝ × ℝ, 1 ≤ p.1 ∧ p.2 ∈ Set.Ioo 0 (1 / 2) ∧
      thresholdEquations p.1 p.2 := by
  obtain ⟨r₀, hr₀, hl, _⟩ := exists_square_threshold
  obtain ⟨θ₀, hθ₀, hF₀, hd₀⟩ := threshold_has_contact hr₀.1 hl
  refine ⟨(r₀ / 2, θ₀), ⟨by linarith [hr₀.1], hθ₀, ?_⟩, ?_⟩
  · exact (thresholdEquations_iff (by linarith [hr₀.1]) hθ₀).mpr ⟨hF₀, hd₀⟩
  · rintro ⟨ρ, θ⟩ ⟨hρ, hθ, he⟩
    obtain ⟨hF, hd⟩ := (thresholdEquations_iff hρ hθ).mp he
    obtain ⟨hρeq, hθeq⟩ := threshold_contact_unique hr₀.1 hl hθ₀ hF₀ hρ hθ hF hd
    exact Prod.ext hρeq hθeq

end

end UnifiedPSD.C4ThresholdContact
