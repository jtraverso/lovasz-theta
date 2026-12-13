import C4ThresholdContact
import C4EtaCurve

/-! # Exact maximizing locations and the complete analytic square curve -/

namespace UnifiedPSD.C4CurveTheorem

open C4Curve C4PoweredCurve C4StrictCurve C4Critical C4Maximizer C4ThresholdContact
open GraphC4 GraphC4Power GraphPoweredRetention GraphFullThreshold

noncomputable section

theorem denom_max_iff_graph_contact {r θ : ℝ} (hr : 2 ≤ r)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    rayDenom (r / 2) θ = maxDenom (r / 2) ↔
      J (r / 2) (kappa square r) θ = 1 := by
  have hρ : 1 ≤ r / 2 := by linarith
  have hk := kappa_square_eq_two_div_max r hr
  have hm : 0 < maxDenom (r / 2) := by linarith [maxDenom_ge_two hρ]
  have hd := rayDenom_pos hρ hθ
  constructor
  · intro he
    rw [hk]
    change J (r / 2) (2 / maxDenom (r / 2)) θ = 1
    rw [← he]
    exact rayTau_boundary hρ hθ
  · intro he
    have hkv : kappa square r * V (r / 2) θ ≤ 1 / 2 := by
      have hh := mul_le_mul_of_nonneg_right (kappa_le_one square r)
        (V_nonneg (ρ := r / 2) hθ.1)
      simp only [one_mul] at hh
      exact hh.trans (V_le_half hρ hθ)
    have ht := boundary_eq_rayTau hρ hθ (kappa_nonneg square r) hkv he
    rw [hk] at ht
    change 2 / maxDenom (r / 2) = 2 / rayDenom (r / 2) θ at ht
    field_simp [hm.ne', hd.ne'] at ht
    linarith

theorem unique_maximizer_below_full {r : ℝ} (hr : 2 ≤ r)
    (hk : kappa square r < 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        rayDenom (r / 2) x = maxDenom (r / 2) ↔ x = θ := by
  obtain ⟨θ, hθ, hj⟩ := exists_active_interior_ray hr hk
  have hρ : 1 ≤ r / 2 := by linarith
  have hkp : 0 < kappa square r := by
    rw [kappa_square_eq_two_div_max r hr]
    exact scalarRetention_pos hρ
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), J (r / 2) (kappa square r) x ≤ 1 :=
    (le_kappa_square_iff_ray r (kappa square r) hr
      (kappa_nonneg square r) (kappa_le_one square r)).mp le_rfl
  have hmθ : IsMaxOn (J (r / 2) (kappa square r)) (Set.Icc 0 (1 / 2)) θ := by
    intro x hx
    change J (r / 2) (kappa square r) x ≤ J (r / 2) (kappa square r) θ
    rw [hj]
    exact hf x hx
  refine ⟨θ, hθ, ?_⟩
  intro x hx
  rw [denom_max_iff_graph_contact hr hx]
  constructor
  · intro hjx
    have hx₀ : 0 < x := by
      by_contra hh
      have he : x = 0 := by linarith [hx.1]
      rw [he, J_zero (by linarith : r / 2 ≠ 0)] at hjx
      linarith
    have hx₁ : x < 1 / 2 := by
      by_contra hh
      have he : x = 1 / 2 := by linarith [hx.2]
      have hm := J_strictMono_factor hρ hx ⟨hkp.le, hk.le⟩
        (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hk
      change J (r / 2) (kappa square r) x < J (r / 2) 1 x at hm
      rw [hjx, he] at hm
      linarith [J_half_le_one hρ]
    have hmx : IsMaxOn (J (r / 2) (kappa square r)) (Set.Icc 0 (1 / 2)) x := by
      intro y hy
      change J (r / 2) (kappa square r) y ≤ J (r / 2) (kappa square r) x
      rw [hjx]
      exact hf y hy
    exact interior_global_max_unique hρ ⟨hkp, hk.le⟩ ⟨hx₀, hx₁⟩ hθ hmx hmθ
  · rintro rfl
    exact hj

theorem maximizers_at_threshold {r₀ θ₀ : ℝ} (hr₀ : 2 < r₀)
    (hl : IsLeast (fullRetentionExponents square) r₀)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 (1 / 2)) (hF₀ : J (r₀ / 2) 1 θ₀ = 1)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (1 / 2)) :
    rayDenom (r₀ / 2) x = maxDenom (r₀ / 2) ↔ x = 0 ∨ x = θ₀ := by
  rw [denom_max_iff_graph_contact hr₀.le hx, hl.1.2]
  have hf : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), J (r₀ / 2) 1 y ≤ 1 := by
    apply (le_kappa_square_iff_ray r₀ 1 hr₀.le (by norm_num) le_rfl).mp
    rw [hl.1.2]
  constructor
  · intro he
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx₁ : x < 1 / 2 := by
      apply lt_of_le_of_ne hx.2
      intro hhalf
      rw [hhalf] at he
      linarith [J_half_lt_one (by linarith : 1 < r₀ / 2)]
    apply interior_global_max_unique (by linarith : 1 ≤ r₀ / 2)
      (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num) ⟨hx₀, hx₁⟩ hθ₀
    · intro y hy
      change J (r₀ / 2) 1 y ≤ J (r₀ / 2) 1 x
      rw [he]
      exact hf y hy
    · intro y hy
      change J (r₀ / 2) 1 y ≤ J (r₀ / 2) 1 θ₀
      rw [hF₀]
      exact hf y hy
  · rintro (rfl | rfl)
    · exact J_zero (by linarith : r₀ / 2 ≠ 0) 1
    · exact hF₀

theorem unique_zero_maximizer_above_threshold {r₀ r : ℝ} (hr₀ : 2 < r₀)
    (hl : IsLeast (fullRetentionExponents square) r₀) (hr : r₀ < r)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (1 / 2)) :
    rayDenom (r / 2) x = maxDenom (r / 2) ↔ x = 0 := by
  have hk : kappa square r = 1 := (fullRetentionExponents_mono square hl.1 hr.le).2
  rw [denom_max_iff_graph_contact (by linarith : 2 ≤ r) hx, hk]
  constructor
  · intro he
    by_contra hx0
    have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hs := J_strictAnti_exponent (by linarith : 1 ≤ r₀ / 2)
      (by linarith : r₀ / 2 < r / 2)
      (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num) ⟨hx₀, hx.2⟩
    have hf := (le_kappa_square_iff_ray r₀ 1 hr₀.le (by norm_num) le_rfl).mp
      (show 1 ≤ kappa square r₀ by rw [hl.1.2]) x hx
    change J (r₀ / 2) 1 x ≤ 1 at hf
    rw [he] at hs
    linarith
  · rintro rfl
    exact J_zero (by linarith : r / 2 ≠ 0) 1

end

end UnifiedPSD.C4CurveTheorem
