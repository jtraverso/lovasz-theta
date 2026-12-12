import C4CurveTheorem

/-! # Certified derivative brackets locate every interior global maximum -/

namespace UnifiedPSD.C4CriticalBracket

open C4Curve C4PoweredCurve C4StrictCurve C4Critical C4Maximizer C4ThresholdContact

noncomputable section

def D (ρ θ : ℝ) : ℝ :=
  ρ * (-(1 - θ) ^ (ρ - 1) + 2 * θ ^ (ρ - 1) * (1 - 2 * θ ^ ρ))

theorem continuous_D {ρ : ℝ} (hρ : 1 < ρ) : Continuous (D ρ) := by
  have hp : 0 ≤ ρ - 1 := by linarith
  have hc : Continuous (fun θ : ℝ => (1 - θ) ^ (ρ - 1)) :=
    (Real.continuous_rpow_const hp).comp (continuous_const.sub continuous_id)
  have hs : Continuous (fun θ : ℝ => θ ^ (ρ - 1)) := Real.continuous_rpow_const hp
  have hv : Continuous (fun θ : ℝ => θ ^ ρ) := Real.continuous_rpow_const (by linarith)
  exact (hc.neg.add ((hs.const_mul 2).mul (continuous_const.sub (hv.const_mul 2)))).const_mul ρ

theorem D_zero {ρ : ℝ} (hρ : 1 < ρ) : D ρ 0 = -ρ := by
  simp [D, Real.zero_rpow (by linarith : ρ - 1 ≠ 0), Real.zero_rpow (by linarith : ρ ≠ 0)]

theorem D_eq_deriv {ρ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    D ρ θ = deriv (J ρ 1) θ := by
  rw [(hasDerivAt_J hθ).deriv]
  simp [D, V]

theorem critical_eq_one_of_two {ρ a b c : ℝ} (hρ : 1 < ρ)
    (ha : a ∈ Set.Ioo 0 (1 / 2)) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hc : c ∈ Set.Ioo 0 (1 / 2)) (hab : a < b)
    (hda : deriv (J ρ 1) a = 0) (hdb : deriv (J ρ 1) b = 0)
    (hdc : deriv (J ρ 1) c = 0) : c = a ∨ c = b := by
  have ht : (1 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  rcases lt_trichotomy c a with hca | hca | hac
  · exact (no_three_critical_points hρ ht hc hb hca hab hdc hda hdb).elim
  · exact Or.inl hca
  · rcases lt_trichotomy c b with hcb | hcb | hbc
    · exact (no_three_critical_points hρ ht ha hb hac hcb hda hdc hdb).elim
    · exact Or.inr hcb
    · exact (no_three_critical_points hρ ht ha hc hab hbc hda hdb hdc).elim

/-- A positive-to-negative derivative bracket contains every interior
global maximum. The second possible stationary point is proved to lie on
a strictly increasing branch and therefore cannot be a global maximum. -/
theorem interior_max_in_bracket {ρ l u c : ℝ} (hρ : 1 < ρ)
    (hl : 0 < l) (hlu : l < u) (hu : u < 1 / 2)
    (hdL : 0 < D ρ l) (hdU : D ρ u < 0)
    (hc : c ∈ Set.Ioo 0 (1 / 2))
    (hmax : IsMaxOn (J ρ 1) (Set.Icc 0 (1 / 2)) c) : c ∈ Set.Ioo l u := by
  have hDc := continuous_D hρ
  obtain ⟨a, ha, hDa⟩ := intermediate_value_Ioo hl.le hDc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (D ρ 0) (D ρ l) by rw [D_zero hρ]; exact ⟨by linarith, hdL⟩)
  obtain ⟨b, hb, hDb⟩ := intermediate_value_Ioo' hlu.le hDc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (D ρ u) (D ρ l) from ⟨hdU, hdL⟩)
  have ha' : a ∈ Set.Ioo 0 (1 / 2) := ⟨ha.1, ha.2.trans (hlu.trans hu)⟩
  have hb' : b ∈ Set.Ioo 0 (1 / 2) := ⟨hl.trans hb.1, hb.2.trans hu⟩
  have hab : a < b := ha.2.trans hb.1
  have hda : deriv (J ρ 1) a = 0 := (D_eq_deriv ha').symm.trans hDa
  have hdb : deriv (J ρ 1) b = 0 := (D_eq_deriv hb').symm.trans hDb
  have hdpos : ∀ x ∈ Set.Ioo a l, 0 < deriv (J ρ 1) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo 0 (1 / 2) := ⟨ha.1.trans hx.1, hx.2.trans (hlu.trans hu)⟩
    rw [← D_eq_deriv hx']
    by_contra hh
    obtain ⟨d, hd, hDd⟩ := intermediate_value_Icc hx.2.le hDc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (D ρ x) (D ρ l) from ⟨le_of_not_gt hh, hdL.le⟩)
    have hd' : d ∈ Set.Ioo 0 (1 / 2) :=
      ⟨hx'.1.trans_le hd.1, hd.2.trans_lt (hlu.trans hu)⟩
    have hdd : deriv (J ρ 1) d = 0 := (D_eq_deriv hd').symm.trans hDd
    exact no_three_critical_points hρ (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      ha' hb' (hx.1.trans_le hd.1) (hd.2.trans_lt hb.1) hda hdd hdb
  have hmono : StrictMonoOn (J ρ 1) (Set.Icc a l) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_J (by linarith : 0 ≤ ρ)).continuousOn
    simpa only [interior_Icc] using hdpos
  have hdc := (hmax.isLocalMax (Icc_mem_nhds hc.1 hc.2)).deriv_eq_zero
  rcases critical_eq_one_of_two hρ ha' hb' hc hab hda hdb hdc with he | he
  · have hg := hmono ⟨le_rfl, ha.2.le⟩ ⟨ha.2.le, le_rfl⟩ ha.2
    have hm := hmax (show l ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hl.le, (hlu.trans hu).le⟩)
    change J ρ 1 l ≤ J ρ 1 c at hm
    rw [he] at hm
    linarith
  · simpa only [he] using hb

theorem bracket_gap_implies_strict_full {ρ l u : ℝ} (hρ : 1 < ρ)
    (hl : 0 < l) (hlu : l < u) (hu : u < 1 / 2)
    (hdL : 0 < D ρ l) (hdU : D ρ u < 0)
    (hgap : ∀ x ∈ Set.Icc l u, J ρ 1 x < 1) :
    ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), J ρ 1 x < 1 := by
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), J ρ 1 x ≤ 1 := by
    obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMaxOn
      (show (Set.Icc (0 : ℝ) (1 / 2)).Nonempty from ⟨0, by norm_num⟩)
      (continuous_J (t := (1 : ℝ)) (by linarith : 0 ≤ ρ)).continuousOn
    have hmc : J ρ 1 c ≤ 1 := by
      by_cases hc0 : c = 0
      · rw [hc0, J_zero (by linarith : ρ ≠ 0)]
      by_cases hch : c = 1 / 2
      · rw [hch]
        exact (J_half_lt_one hρ).le
      have hci : c ∈ Set.Ioo 0 (1 / 2) :=
        ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0), lt_of_le_of_ne hc.2 hch⟩
      have hb := interior_max_in_bracket hρ hl hlu hu hdL hdU hci hm
      exact (hgap c ⟨hb.1.le, hb.2.le⟩).le
    intro x hx
    exact (hm hx).trans hmc
  intro x hx
  by_cases hxh : x = 1 / 2
  · rw [hxh]
    exact J_half_lt_one hρ
  apply lt_of_le_of_ne (hf x ⟨hx.1.le, hx.2⟩)
  intro he
  have hm : IsMaxOn (J ρ 1) (Set.Icc 0 (1 / 2)) x := by
    intro y hy
    change J ρ 1 y ≤ J ρ 1 x
    rw [he]
    exact hf y hy
  have hb := interior_max_in_bracket hρ hl hlu hu hdL hdU
    ⟨hx.1, lt_of_le_of_ne hx.2 hxh⟩ hm
  have hh := hgap x ⟨hb.1.le, hb.2.le⟩
  linarith

end

end UnifiedPSD.C4CriticalBracket
