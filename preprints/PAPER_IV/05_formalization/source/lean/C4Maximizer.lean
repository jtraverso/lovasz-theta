import C4Critical

/-! # Uniqueness and contact control for square maxima -/

namespace UnifiedPSD.C4Maximizer

open C4Curve C4PoweredCurve C4StrictCurve C4Critical

noncomputable section

theorem continuous_J {ρ t : ℝ} (hρ : 0 ≤ ρ) : Continuous (J ρ t) := by
  have hu : Continuous (U ρ) := (Real.continuous_rpow_const hρ).comp
    (continuous_const.sub continuous_id)
  have hv : Continuous (V ρ) := Real.continuous_rpow_const hρ
  exact ((hu.const_mul t).add (hv.const_mul (2 * t))).sub ((hv.pow 2).const_mul (2 * t ^ 2))

theorem continuous_J_clamped (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => J (max p.1 1) t p.2) := by
  have he : Continuous (fun p : ℝ × ℝ => max p.1 1) := continuous_fst.max continuous_const
  have hu : Continuous (fun p : ℝ × ℝ => U (max p.1 1) p.2) :=
    (continuous_const.sub continuous_snd).rpow he (fun p => Or.inr (by
      have h := le_max_right p.1 (1 : ℝ); linarith))
  have hv : Continuous (fun p : ℝ × ℝ => V (max p.1 1) p.2) :=
    continuous_snd.rpow he (fun p => Or.inr (by
      have h := le_max_right p.1 (1 : ℝ); linarith))
  exact ((hu.const_mul t).add (hv.const_mul (2 * t))).sub ((hv.pow 2).const_mul (2 * t ^ 2))

theorem interior_global_max_unique_gt_one {ρ t a b : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Set.Ioc 0 1) (ha : a ∈ Set.Ioo 0 (1 / 2)) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hma : IsMaxOn (J ρ t) (Set.Icc 0 (1 / 2)) a)
    (hmb : IsMaxOn (J ρ t) (Set.Icc 0 (1 / 2)) b) : a = b := by
  wlog hab : a < b
  · rcases lt_trichotomy a b with h | h | h
    · exact this hρ ht ha hb hma hmb h
    · exact h
    · exact (this hρ ht hb ha hmb hma h).symm
  have hda := (hma.isLocalMax (Icc_mem_nhds ha.1 ha.2)).deriv_eq_zero
  have hdb := (hmb.isLocalMax (Icc_mem_nhds hb.1 hb.2)).deriv_eq_zero
  have he : J ρ t a = J ρ t b := le_antisymm (hmb ⟨ha.1.le, ha.2.le⟩)
    (hma ⟨hb.1.le, hb.2.le⟩)
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab
    (continuous_J (by linarith : 0 ≤ ρ)).continuousOn he
  exact (no_three_critical_points hρ ht ha hb hc.1 hc.2 hda hdc hdb).elim

theorem interior_global_max_unique_one {t a b : ℝ} (ht : 0 < t)
    (ha : a ∈ Set.Ioo 0 (1 / 2)) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hma : IsMaxOn (J 1 t) (Set.Icc 0 (1 / 2)) a)
    (hmb : IsMaxOn (J 1 t) (Set.Icc 0 (1 / 2)) b) : a = b := by
  by_contra hne
  have hmid : (a + b) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hm := hma hmid
  change J 1 t ((a + b) / 2) ≤ J 1 t a at hm
  have he : J 1 t a = J 1 t b := le_antisymm (hmb ⟨ha.1.le, ha.2.le⟩)
    (hma ⟨hb.1.le, hb.2.le⟩)
  have hi : 2 * J 1 t ((a + b) / 2) - J 1 t a - J 1 t b = t ^ 2 * (a - b) ^ 2 := by
    simp only [J, U, V, Real.rpow_one]
    ring
  have hp := mul_pos (sq_pos_of_pos ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  nlinarith

theorem interior_global_max_unique {ρ t a b : ℝ} (hρ : 1 ≤ ρ)
    (ht : t ∈ Set.Ioc 0 1) (ha : a ∈ Set.Ioo 0 (1 / 2)) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hma : IsMaxOn (J ρ t) (Set.Icc 0 (1 / 2)) a)
    (hmb : IsMaxOn (J ρ t) (Set.Icc 0 (1 / 2)) b) : a = b := by
  rcases eq_or_lt_of_le hρ with he | hlt
  · subst ρ
    exact interior_global_max_unique_one ht.1 ha hb hma hmb
  · exact interior_global_max_unique_gt_one hlt ht ha hb hma hmb

theorem J_half_lt_one {ρ : ℝ} (hρ : 1 < ρ) : J ρ 1 (1 / 2) < 1 := by
  have hv : V ρ (1 / 2) < 1 / 2 := Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num) hρ
  have hv₀ := V_nonneg (ρ := ρ) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hu : U ρ (1 / 2) = V ρ (1 / 2) := by norm_num [U, V]
  dsimp [J]
  rw [hu]
  nlinarith [mul_pos (show 0 < 1 - V ρ (1 / 2) by linarith)
    (show 0 < 1 - 2 * V ρ (1 / 2) by linarith)]

/-- A strict gap below one holds near the zero endpoint uniformly on any
closed exponent range whose lower endpoint exceeds one. -/
theorem uniform_near_zero_gap {a : ℝ} (ha : 1 < a) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ ρ, a ≤ ρ →
      ∀ θ ∈ Set.Ioc 0 ε, J ρ 1 θ < 1 := by
  let δ : ℝ := (1 / 4 : ℝ) ^ (a - 1)⁻¹
  let ε := min (1 / 4 : ℝ) δ
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hε : 0 < ε := lt_min (by norm_num) hδ
  have hεh : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, ⟨hε, hεh⟩, ?_⟩
  intro ρ hρ θ hθ
  have hθh : θ < 1 / 2 := lt_of_le_of_lt hθ.2 hεh
  have hpow : θ ^ (a - 1) ≤ 1 / 4 := by
    have hh := Real.rpow_le_rpow hθ.1.le (hθ.2.trans (min_le_right _ _))
      (show 0 ≤ a - 1 by linarith)
    simpa only [δ, Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by linarith : a - 1 ≠ 0)] using hh
  have huv : U ρ θ ≤ 1 - θ := Real.rpow_le_self_of_le_one
    (by linarith) (by linarith [hθ.1]) (by linarith)
  have hv : V ρ θ ≤ θ ^ a := Real.rpow_le_rpow_of_exponent_ge hθ.1
    (by linarith) hρ
  have hexp : θ ^ a = θ * θ ^ (a - 1) := by
    rw [Real.rpow_sub_one hθ.1.ne']
    field_simp [hθ.1.ne']
  have hsmall : 2 * θ ^ a ≤ θ / 2 := by
    have hh := mul_le_mul_of_nonneg_left hpow hθ.1.le
    rw [← hexp] at hh
    linarith
  dsimp [J]
  nlinarith [sq_nonneg (V ρ θ), hθ.1]

/-- Every interior critical contact with level one is a global full-retention
contact. An earlier excess would force three interior critical points. -/
theorem critical_contact_implies_full {ρ a : ℝ} (hρ : 1 < ρ)
    (ha : a ∈ Set.Ioo 0 (1 / 2)) (hFa : J ρ 1 a = 1) (hda : deriv (J ρ 1) a = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), J ρ 1 x ≤ 1 := by
  intro x hx
  by_contra hbad
  have hxval : 1 < J ρ 1 x := lt_of_not_ge hbad
  have hcont := continuous_J (t := (1 : ℝ)) (by linarith : 0 ≤ ρ)
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) (1 / 2)).Nonempty from ⟨0, by norm_num⟩) hcont.continuousOn
  have hcval : 1 < J ρ 1 c := hxval.trans_le (hmax hx)
  have hc₀ : 0 < c := by
    by_contra hh
    have he : c = 0 := by linarith [hc.1]
    rw [he, J_zero (by linarith : ρ ≠ 0)] at hcval
    exact (lt_irrefl 1) hcval
  have hc₁ : c < 1 / 2 := by
    by_contra hh
    have he : c = 1 / 2 := by linarith [hc.2]
    rw [he] at hcval
    linarith [J_half_lt_one hρ]
  have hdc := (hmax.isLocalMax (Icc_mem_nhds hc₀ hc₁)).deriv_eq_zero
  have hca : c ≠ a := by intro he; rw [he, hFa] at hcval; exact (lt_irrefl 1) hcval
  by_cases hclt : c < a
  · obtain ⟨ε, hε, hgap⟩ := uniform_near_zero_gap hρ
    let u := min (c / 2) ε
    have hu₀ : 0 < u := lt_min (by linarith) hε.1
    have huε : u ≤ ε := min_le_right _ _
    have huc : u < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have huval : J ρ 1 u < 1 := hgap ρ le_rfl u ⟨hu₀, huε⟩
    obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Set.Icc (0 : ℝ) c).Nonempty from ⟨0, ⟨le_rfl, hc₀.le⟩⟩) hcont.continuousOn
    have hbval : J ρ 1 b < 1 := (hmin ⟨hu₀.le, huc.le⟩).trans_lt huval
    have hb₀ : 0 < b := by
      by_contra hh
      have he : b = 0 := by linarith [hb.1]
      rw [he, J_zero (by linarith : ρ ≠ 0)] at hbval
      exact (lt_irrefl 1) hbval
    have hbc : b < c := by
      by_contra hh
      have he : b = c := by linarith [hb.2]
      rw [he] at hbval
      linarith
    have hdb := (hmin.isLocalMin (Icc_mem_nhds hb₀ hbc)).deriv_eq_zero
    exact no_three_critical_points hρ (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      ⟨hb₀, hbc.trans hc₁⟩ ha hbc hclt hdb hdc hda
  · have hac : a < c := lt_of_le_of_ne (le_of_not_gt hclt) (Ne.symm hca)
    obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_zero ha.1 hcont.continuousOn
      ((J_zero (by linarith : ρ ≠ 0) 1).trans hFa.symm)
    exact no_three_critical_points hρ (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      ⟨hb.1, hb.2.trans ha.2⟩ ⟨hc₀, hc₁⟩ hb.2 hac hdb hda hdc

end

end UnifiedPSD.C4Maximizer
