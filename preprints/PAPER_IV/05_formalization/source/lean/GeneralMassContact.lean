import GeneralMassTranscendence
import FinitePowerPolynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Existence of a positive stationary contact at every optimal even-clique mass. -/

open scoped BigOperators
namespace UnifiedPSD.GeneralMassContact
open Set Filter PoissonRoute GraphEvenClique FinitePowerPolynomial

noncomputable def coefficient (s : ℕ) (m : ℝ) (j : ℕ) : ℝ :=
  layerMoment s ((s : ℝ) - m) j / (j.factorial : ℝ)

theorem coefficient_continuous (s j : ℕ) : Continuous (fun m => coefficient s m j) := by
  unfold coefficient layerMoment
  fun_prop

theorem value_eq_ray (s : ℕ) (m t : ℝ) :
    value s (coefficient s) m t = generalLayerRay s m t := by
  rw [generalLayerRay_eq_layerProfile]
  unfold value coefficient layerProfile
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coefficient_zero (s : ℕ) (m : ℝ) : coefficient s m 0 = 1 := by
  simp [coefficient, layerMoment, layerBase]

theorem first_moment (s : ℕ) (hs : 2 ≤ s) (d : ℝ) :
    layerMoment s d 1 = ((s : ℝ) - d) / (2 * s - 1) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := by linarith
  have hden : 2 * (s : ℝ) - 1 ≠ 0 := by linarith
  simp only [layerMoment, layerBase, Finset.prod_range_one, Nat.cast_zero,
    sub_zero, mul_zero, Nat.cast_one, one_mul]
  field_simp

theorem coefficient_one (s : ℕ) (hs : 2 ≤ s) (m : ℝ) :
    coefficient s m 1 = m / (2 * s - 1) := by
  simp [coefficient, first_moment s hs, sub_sub_cancel]

theorem strict_second_gap (s : ℕ) (hs : 3 ≤ s) :
    2 * coefficient s (theta s (by omega)) 2 <
      (theta s (by omega) / (2 * s - 1)) ^ 2 := by
  let θ := theta s (by omega)
  let d := (s : ℝ) - θ
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hθ := theta_spec s (show 2 ≤ s by omega)
  have hpass := (general_common_mean_mass_iff (show 2 ≤ s by omega)
    hθ.1.1.le hθ.1.2.le).mp hθ.2.1
  have hsign : layerSign s d 1 < 0 := layer_strict_quadratic_necessary hs
    (by dsimp [d, θ]; linarith [hθ.1.2]) (by dsimp [d, θ]; linarith [hθ.1.1]) (by
      intro t ht
      rw [← generalLayerRay_eq_layerProfile]
      simpa [d, θ, sub_sub_cancel, div_mul_eq_mul_div] using hpass t ht.le)
  have hbase : 0 < layerBase s 1 := by
    simp only [layerBase, Finset.prod_range_one, Nat.cast_zero, sub_zero, mul_zero]
    exact div_pos (by linarith) (by linarith)
  have hscale : 0 < (s : ℝ) * (2 * s - 1) * (2 * s - 1 - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hid := layer_moment_difference (r := s) (j := 1) (by omega) d
  rw [first_moment s (by omega)] at hid
  norm_num only [Nat.cast_one, one_mul, mul_one] at hid
  have hneg : layerMoment s d 2 - (θ / (2 * s - 1)) ^ 2 < 0 := by
    have hh : (s : ℝ) * (2 * s - 1) * (2 * s - 1 - 2) *
        (layerMoment s d 2 - (θ / (2 * s - 1)) ^ 2) < 0 := by
      have he : (s : ℝ) - d = θ := by dsimp [d]; ring
      rw [he] at hid
      rw [pow_two, hid]
      exact mul_neg_of_pos_of_neg hbase hsign
    exact neg_of_mul_neg_right hh hscale.le
  change 2 * (layerMoment s d 2 / (2 : ℝ)) < (θ / (2 * s - 1)) ^ 2
  linarith

/-- The optimal mass in every even order at least six has a genuine positive
contact. The contact is extracted from infeasible masses by compactness;
neither an optimizer activity nor a numerical bracket is assumed. -/
theorem exists_positive_contact (s : ℕ) (hs : 3 ≤ s) :
    ∃ t : ℝ, 0 < t ∧
      generalLayerRay s (theta s (by omega)) t =
        Real.exp (theta s (by omega) / (2 * s - 1) * t) := by
  let θ := theta s (by omega)
  let a := fun m : ℝ => m / (2 * s - 1)
  let F := fun m t => Real.exp (a m * t) - value s (coefficient s) m t
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : 0 < 2 * (s : ℝ) - 1 := by linarith
  have hθ := theta_spec s (show 2 ≤ s by omega)
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [hθ.1.1]
  have hθs : θ < s := hθ.1.2
  have hgood : ∀ t, 0 ≤ t → 0 ≤ F θ t := by
    intro t ht
    dsimp [F, a]
    rw [value_eq_ray]
    have hh := (general_common_mean_mass_iff (show 2 ≤ s by omega)
      hθ.1.1.le hθ.1.2.le).mp hθ.2.1 t ht
    exact sub_nonneg.mpr (by simpa [θ, div_mul_eq_mul_div] using hh)
  obtain ⟨b₀, δ, hb₀, hδ, hsmall⟩ := uniform_small (by omega : 2 ≤ s)
    (coefficient s) a (coefficient_continuous s) (by dsimp [a]; fun_prop)
    (coefficient_zero s) (coefficient_one s (by omega)) θ (strict_second_gap s hs)
  let b := min b₀ (s : ℝ)
  have hθb : θ < b := lt_min hb₀ hθs
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbs : b ≤ s := min_le_right _ _
  obtain ⟨T, _, hlarge⟩ := uniform_large s (coefficient s) a
    (coefficient_continuous s) θ b (a θ) hθb.le (div_pos hθ0 hden) (by
      intro m hm
      exact div_le_div_of_nonneg_right hm.1 hden.le)
  obtain ⟨t, _, ht, he⟩ := PositiveContactCompact.contact_of_bounded_obstructions
    F θ b δ T hθb hδ (by
      have hv := value_continuous s (coefficient s) (coefficient_continuous s)
      dsimp [F, a]
      fun_prop) hgood (by
      intro m hm
      have hms : m ≤ s := hm.2.trans hbs
      have hlo : (s : ℝ) - 1 ≤ m := hθ.1.1.le.trans hm.1.le
      have hnot : ¬ ∀ t : ℝ, 0 ≤ t → generalLayerRay s m t ≤
          Real.exp (m * t / (2 * s - 1)) := by
        intro hp
        have hmem := (general_common_mean_mass_iff (show 2 ≤ s by omega) hlo hms).mpr hp
        exact (not_le_of_gt hm.1) (hθ.2.2 hmem)
      push Not at hnot
      obtain ⟨t, ht, hbad⟩ := hnot
      have hneg : F m t < 0 := by
        dsimp [F, a]
        rw [value_eq_ray]
        exact sub_neg.mpr (by simpa [div_mul_eq_mul_div] using hbad)
      have hdt : δ ≤ t := by
        by_contra! hh
        exact (not_lt_of_ge (sub_nonneg.mpr
          (hsmall m ⟨hm.1.le, hm.2.trans hbb₀⟩ t ⟨ht, hh.le⟩))) hneg
      have htT : t ≤ T := by
        by_contra! hh
        exact (not_lt_of_ge (sub_nonneg.mpr
          (hlarge m ⟨hm.1.le, hm.2⟩ t hh.le))) hneg
      exact ⟨t, ⟨hdt, htT⟩, hneg⟩)
  refine ⟨t, ht, ?_⟩
  dsimp [F, a] at he
  rw [value_eq_ray] at he
  exact (sub_eq_zero.mp he).symm

theorem exists_stationary_contact (s : ℕ) (hs : 3 ≤ s) :
    ∃ t : ℝ, 0 < t ∧
      generalLayerRay s (theta s (by omega)) t =
        Real.exp (theta s (by omega) / (2 * s - 1) * t) ∧
      HasDerivAt (generalLayerRay s (theta s (by omega)))
        (theta s (by omega) / (2 * s - 1) *
          Real.exp (theta s (by omega) / (2 * s - 1) * t)) t := by
  obtain ⟨t, ht, hv⟩ := exists_positive_contact s hs
  let θ := theta s (by omega)
  let a := θ / (2 * s - 1)
  let F := fun x : ℝ => Real.exp (a * x) - generalLayerRay s θ x
  have hθ := theta_spec s (show 2 ≤ s by omega)
  have hder : HasDerivAt (generalLayerRay s θ) (first s (coefficient s) θ t) t := by
    have he : value s (coefficient s) θ = generalLayerRay s θ := by
      funext x; exact value_eq_ray s θ x
    rw [← he]
    exact value_derivative s (coefficient s) θ t
  have hFder : HasDerivAt F
      (a * Real.exp (a * t) - first s (coefficient s) θ t) t := by
    convert (((hasDerivAt_id t).const_mul a).exp).sub hder using 1
    · rfl
    · simp; ring
  have hmin : IsLocalMin F t := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    change F t ≤ F x
    have he : F t = 0 := by dsimp [F, a, θ]; rw [hv]; ring
    rw [he]
    dsimp [F, a]
    exact sub_nonneg.mpr (by
      have hh := (general_common_mean_mass_iff (show 2 ≤ s by omega)
        hθ.1.1.le hθ.1.2.le).mp hθ.2.1 x hx.le
      simpa [θ, div_mul_eq_mul_div] using hh)
  have hz := hmin.hasDerivAt_eq_zero hFder
  refine ⟨t, ht, hv, ?_⟩
  convert hder using 1
  exact sub_eq_zero.mp hz

/-- Complete general transcendence statement for the actual optimal mass. -/
theorem theta_transcendental (s : ℕ) (hs : 3 ≤ s) :
    Transcendental ℚ (theta s (by omega)) := by
  obtain ⟨t, ht, hv, hd⟩ := exists_stationary_contact s hs
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hθ := theta_spec s (show 2 ≤ s by omega)
  exact GeneralMassTranscendence.mass_transcendental_of_contact s (by omega)
    _ t (by linarith [hθ.1.1]) ht hv hd

end UnifiedPSD.GeneralMassContact
