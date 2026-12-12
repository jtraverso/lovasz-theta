import C4PoweredCurve
import GraphFullThreshold

/-! # Strict increase and the attained full-retention threshold of the square -/

namespace UnifiedPSD.C4StrictCurve

open C4Curve C4PoweredCurve GraphC4 GraphC4Power GraphPoweredRetention GraphFullThreshold

noncomputable section

theorem J_half_le_one {ρ : ℝ} (hρ : 1 ≤ ρ) : J ρ 1 (1 / 2) ≤ 1 := by
  have hv := V_nonneg (ρ := ρ) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hvh := V_le_half hρ (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
  have hu : U ρ (1 / 2) = V ρ (1 / 2) := by norm_num [U, V]
  dsimp [J]
  rw [hu]
  nlinarith [mul_nonneg (show 0 ≤ 1 - V ρ (1 / 2) by linarith)
    (show 0 ≤ 1 - 2 * V ρ (1 / 2) by linarith)]

theorem exists_active_interior_ray {r : ℝ} (hr : 2 ≤ r) (hk : kappa square r < 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2), J (r / 2) (kappa square r) θ = 1 := by
  have hρ : 1 ≤ r / 2 := by linarith
  obtain ⟨θ, hθ, hmax⟩ := maxDenom_attained hρ
  have ht : kappa square r = rayTau (r / 2) θ := by
    rw [kappa_square_eq_two_div_max r hr]
    change 2 / maxDenom (r / 2) = _
    rw [hmax]
    rfl
  have hj : J (r / 2) (kappa square r) θ = 1 := by
    rw [ht]
    exact rayTau_boundary hρ hθ
  have hθ₀ : 0 < θ := by
    by_contra h
    have he : θ = 0 := by linarith [hθ.1]
    rw [he, rayTau_zero (by linarith : r / 2 ≠ 0)] at ht
    linarith
  have hθ₁ : θ < 1 / 2 := by
    by_contra h
    have he : θ = 1 / 2 := by linarith [hθ.2]
    have hm := J_strictMono_factor hρ hθ
      ⟨kappa_nonneg square r, hk.le⟩ (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hk
    change J (r / 2) (kappa square r) θ < J (r / 2) 1 θ at hm
    rw [hj, he] at hm
    linarith [J_half_le_one hρ]
  exact ⟨θ, ⟨hθ₀, hθ₁⟩, hj⟩

/-- Strict increase holds whenever the upper exponent has not reached full
retention; no differentiability of the optimizing location is assumed. -/
theorem kappa_strict_mono_below_full {r s : ℝ} (hr : 2 ≤ r) (hrs : r < s)
    (hs : kappa square s < 1) : kappa square r < kappa square s := by
  have hs₂ : 2 ≤ s := by linarith
  have hm := kappa_mono square (by linarith : 0 ≤ r) hrs.le
  apply lt_of_le_of_ne hm
  intro he
  obtain ⟨θ, hθ, hj⟩ := exists_active_interior_ray hs₂ hs
  have hkpos : 0 < kappa square s := by
    rw [kappa_square_eq_two_div_max s hs₂]
    exact scalarRetention_pos (by linarith : 1 ≤ s / 2)
  have hstrict := J_strictAnti_exponent (by linarith : 1 ≤ r / 2)
    (by linarith : r / 2 < s / 2) ⟨hkpos, hs.le⟩ ⟨hθ.1, hθ.2.le⟩
  have hfeas := (le_kappa_square_iff_ray r (kappa square r) hr
    (kappa_nonneg square r) (kappa_le_one square r)).mp le_rfl θ ⟨hθ.1.le, hθ.2.le⟩
  change J (r / 2) (kappa square r) θ ≤ 1 at hfeas
  rw [he] at hfeas
  linarith

theorem square_triangleFree : square.CliqueFree 3 := by
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := square.is3Clique_iff.mp hT
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [square] at *

/-- The graph curve has one attained threshold, is strictly increasing up
to it, and is exactly one afterwards. -/
theorem exists_square_threshold :
    ∃ r₀ ∈ Set.Ioc (2 : ℝ) 4,
      IsLeast (fullRetentionExponents square) r₀ ∧
      StrictMonoOn (kappa square) (Set.Icc 2 r₀) ∧
      (∀ r, r₀ ≤ r → kappa square r = 1) ∧
      (∀ r, 2 ≤ r → r < r₀ → kappa square r < 1) := by
  obtain ⟨r₀, hr₀, hl⟩ := triangleFree_exists_least_fullRetention square square_triangleFree
  have hrgt : 2 < r₀ := by
    apply lt_of_le_of_ne hr₀.1
    intro he
    have hk := hl.1.2
    rw [← he, kappa_square_two] at hk
    norm_num at hk
  have hbelow : ∀ r, 2 ≤ r → r < r₀ → kappa square r < 1 := by
    intro r hr hlt
    apply lt_of_le_of_ne (kappa_le_one square r)
    intro he
    exact (not_le.mpr hlt) (hl.2 ⟨hr, he⟩)
  refine ⟨r₀, ⟨hrgt, hr₀.2⟩, hl, ?_, ?_, hbelow⟩
  · intro r hr s hs hrs
    by_cases he : s = r₀
    · subst s
      rw [hl.1.2]
      exact hbelow r hr.1 hrs
    · exact kappa_strict_mono_below_full hr.1 hrs
        (hbelow s (by linarith [hr.1]) (lt_of_le_of_ne hs.2 he))
  · intro r hr
    exact (fullRetentionExponents_mono square hl.1 hr).2

end

end UnifiedPSD.C4StrictCurve
