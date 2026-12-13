import C4PoweredCurve

/-! # Exact reparametrization of the smaller-root square curve -/

namespace UnifiedPSD.C4EtaCurve

open C4Curve C4PoweredCurve GraphC4 GraphPoweredRetention

noncomputable section

theorem etaD_bounds {η : ℝ} (hη : η ∈ Set.Icc 0 (1 / 2)) :
    1 / 2 ≤ etaD η ∧ η ≤ etaD η ∧ etaD η ≤ 1 := by
  have hp : 0 ≤ (1 - η) * (1 - 2 * η) := mul_nonneg (by linarith [hη.2])
    (by linarith [hη.2])
  dsimp [etaD]
  constructor
  · nlinarith [sq_nonneg (η - 1 / 2)]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hη.1 (show 0 ≤ 1 / 2 - η by linarith [hη.2])]

theorem etaObjective_of_boundary {ρ θ η t : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) (ht : 0 < t)
    (hu : t * U ρ θ = etaD η) (hv : t * V ρ θ = η) : etaObjective ρ η = t := by
  have hρne : ρ ≠ 0 := by linarith
  have hsum : (etaD η) ^ (1 / ρ) + η ^ (1 / ρ) = t ^ ρ⁻¹ := by
    rw [← hu, ← hv, one_div,
      Real.mul_rpow ht.le (U_pos (ρ := ρ) hθ.2).le,
      Real.mul_rpow ht.le (V_nonneg (ρ := ρ) hθ.1)]
    dsimp [U, V]
    rw [Real.rpow_rpow_inv (by linarith [hθ.2]) hρne,
      Real.rpow_rpow_inv hθ.1 hρne]
    ring
  rw [etaObjective, hsum, Real.rpow_inv_rpow ht.le hρne]

theorem rayTau_as_etaObjective {ρ θ : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    ∃ η ∈ Set.Icc (0 : ℝ) (1 / 2), rayTau ρ θ = etaObjective ρ η := by
  let t := rayTau ρ θ
  let η := t * V ρ θ
  have ht : 0 < t := rayTau_pos hρ hθ
  have hη : η ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mul_nonneg ht.le (V_nonneg hθ.1), rayTau_V_le_half hρ hθ⟩
  have hJ : J ρ t θ = 1 := rayTau_boundary hρ hθ
  have hu : t * U ρ θ = etaD η := by
    dsimp [J] at hJ
    dsimp [etaD, η]
    nlinarith
  exact ⟨η, hη, (etaObjective_of_boundary hρ hθ ht hu rfl).symm⟩

theorem etaObjective_as_rayTau {ρ η : ℝ} (hρ : 1 ≤ ρ)
    (hη : η ∈ Set.Icc 0 (1 / 2)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (1 / 2), etaObjective ρ η = rayTau ρ θ := by
  have hρne : ρ ≠ 0 := by linarith
  have hp : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
  have hd := etaD_bounds hη
  have hdp : 0 < (etaD η) ^ ρ⁻¹ := Real.rpow_pos_of_pos (by linarith [hd.1]) _
  have hep : 0 ≤ η ^ ρ⁻¹ := Real.rpow_nonneg hη.1 _
  have hep_le : η ^ ρ⁻¹ ≤ (etaD η) ^ ρ⁻¹ := Real.rpow_le_rpow hη.1 hd.2.1 hp
  let s := (etaD η) ^ ρ⁻¹ + η ^ ρ⁻¹
  let θ := η ^ ρ⁻¹ / s
  let t := s ^ ρ
  have hs : 0 < s := by dsimp [s]; linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hs _
  have hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg hep hs.le, ?_⟩
    apply (div_le_iff₀ hs).mpr
    dsimp [s]
    linarith
  have hone : 1 - θ = (etaD η) ^ ρ⁻¹ / s := by
    dsimp [θ]
    field_simp [hs.ne']
    dsimp [s]
    ring
  have hu : t * U ρ θ = etaD η := by
    dsimp [U]
    rw [hone, Real.div_rpow hdp.le hs.le,
      Real.rpow_inv_rpow (by linarith [hd.1]) hρne]
    dsimp [t]
    field_simp [(Real.rpow_pos_of_pos hs ρ).ne']
  have hv : t * V ρ θ = η := by
    dsimp [V, θ]
    rw [Real.div_rpow hep hs.le, Real.rpow_inv_rpow hη.1 hρne]
    dsimp [t]
    field_simp [(Real.rpow_pos_of_pos hs ρ).ne']
  have hJ : J ρ t θ = 1 := by
    dsimp [J]
    rw [hu]
    have hv2 := congrArg (fun x : ℝ => x ^ 2) hv
    dsimp [etaD] at *
    nlinarith
  refine ⟨θ, hθ, ?_⟩
  have he : t = rayTau ρ θ := boundary_eq_rayTau hρ hθ ht.le
    (by rw [hv]; exact hη.2) hJ
  simpa only [etaObjective, one_div, s, t] using he

theorem etaObjective_image_eq_rayTau_image {ρ : ℝ} (hρ : 1 ≤ ρ) :
    etaObjective ρ '' Set.Icc (0 : ℝ) (1 / 2) = rayTau ρ '' Set.Icc (0 : ℝ) (1 / 2) := by
  ext x
  constructor
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨θ, hθ, he⟩ := etaObjective_as_rayTau hρ hη
    exact ⟨θ, hθ, he.symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨η, hη, he⟩ := rayTau_as_etaObjective hρ hθ
    exact ⟨η, hη, he.symm⟩

theorem scalarRetention_eq_sInf_rayTau {ρ : ℝ} (hρ : 1 ≤ ρ) :
    scalarRetention ρ = sInf (rayTau ρ '' Set.Icc (0 : ℝ) (1 / 2)) := by
  apply Eq.symm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨θ, hθ, he⟩ := maxDenom_attained hρ
    exact ⟨θ, hθ, by simp only [rayTau, scalarRetention, he]⟩
  · rintro x ⟨θ, hθ, rfl⟩
    exact scalarRetention_le_rayTau hρ hθ

/-- Formula (4.7), with the reciprocal exponents expressed as 1/(r/2). -/
theorem kappa_square_eq_min_eta (r : ℝ) (hr : 2 ≤ r) :
    kappa square r = sInf (etaObjective (r / 2) '' Set.Icc (0 : ℝ) (1 / 2)) := by
  have hρ : 1 ≤ r / 2 := by linarith
  rw [etaObjective_image_eq_rayTau_image hρ, ← scalarRetention_eq_sInf_rayTau hρ]
  exact kappa_square_eq_two_div_max r hr

end

end UnifiedPSD.C4EtaCurve
