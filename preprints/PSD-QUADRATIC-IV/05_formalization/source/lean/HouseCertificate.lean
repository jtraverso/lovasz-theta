import HouseScalar

/-!
# One polynomial sum-of-squares certificate for the house scalar problem

This additive module leaves the frozen sources unchanged. The new certificate
eliminates the intermediate variable `sqrt (p*q)` from the upper-bound proof.
It does not formalize the reduction from supported graph Gram matrices.
-/

namespace UnifiedPSD.HouseCertificate

open HouseScalar

/-- The polynomial identity depends only on two explicitly stated relations. -/
theorem house_polynomial_sos (h b t p q : ℝ)
    (hh : h ^ 2 = 2) (hb : b ^ 2 = p * q * (1 - p) * (1 - q)) :
    2 * (p + q + p * q) *
        ((20 - 12 * h) - (3 - p * q - (p + q + p * q) * t ^ 2 + 2 * b * t)) =
      2 * ((p + q + p * q) * t - b) ^ 2 +
        q * (2 * p - 3 * h + 4) ^ 2 + p * (2 * q - 3 * h + 4) ^ 2 := by
  have hh' := congrArg (fun x : ℝ => (p + q) * x) hh
  nlinarith only [hh', hb]

/-- No division or positive-denominator hypothesis occurs in the identity. -/
theorem house_global_sos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseD p q * (houseV - houseSide t p q) =
      (houseD p q * t - houseB p q) ^ 2 +
        2 * q * (p - houseY) ^ 2 + 2 * p * (q - houseY) ^ 2 := by
  have h := house_polynomial_sos houseH (houseB p q) t p q houseH_sq
    (houseB_sq p q hp0 hp1 hq0 hq1)
  dsimp [houseD, houseV, houseSide, houseY] at *
  nlinarith only [h]

/-- The sum-of-squares certificate directly proves the positive-budget case. -/
theorem house_upper_from_sos_of_pos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : 0 < houseD p q) : houseSide t p q ≤ houseV := by
  have hid := house_global_sos t p q hp0 hp1 hq0 hq1
  have hn : 0 ≤ (houseD p q * t - houseB p q) ^ 2 +
      2 * q * (p - houseY) ^ 2 + 2 * p * (q - houseY) ^ 2 := by
    positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [hid, hn]

/-- Includes the zero-budget case p=q=0. -/
theorem house_upper_from_sos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseSide t p q ≤ houseV := by
  by_cases hd : 0 < houseD p q
  · exact house_upper_from_sos_of_pos t p q hp0 hp1 hq0 hq1 hd
  · have hdle : houseD p q ≤ 0 := le_of_not_gt hd
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    have hp : p = 0 := by dsimp [houseD] at hdle; linarith
    have hq : q = 0 := by dsimp [houseD] at hdle; linarith
    subst p
    subst q
    simpa [houseSide, houseD, houseB] using houseV_gt_three.le

/-- The attained irrational scalar optimum with the new direct upper proof. -/
theorem house_scalar_maximum_from_sos :
    (∀ t p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      houseSide t p q ≤ houseV) ∧
    houseSide houseT houseY houseY = houseV ∧ Irrational houseV := by
  exact ⟨house_upper_from_sos, houseSide_witness, houseV_irrational⟩

/-- Uniqueness concerns the reduced scalar parameters, not Gram realizations. -/
theorem house_scalar_equality_iff (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseSide t p q = houseV ↔ p = houseY ∧ q = houseY ∧ t = houseT := by
  constructor
  · intro hmax
    have hp : 0 < p := by
      by_contra hn
      have hpz : p = 0 := by linarith
      have hnon : 0 ≤ q * t ^ 2 := mul_nonneg hq0 (sq_nonneg t)
      have heq : 3 - q * t ^ 2 = houseV := by
        simpa [hpz, houseSide, houseD, houseB] using hmax
      linarith [houseV_gt_three]
    have hq : 0 < q := by
      by_contra hn
      have hqz : q = 0 := by linarith
      have hnon : 0 ≤ p * t ^ 2 := mul_nonneg hp0 (sq_nonneg t)
      have heq : 3 - p * t ^ 2 = houseV := by
        simpa [hqz, houseSide, houseD, houseB] using hmax
      linarith [houseV_gt_three]
    have hid := house_global_sos t p q hp0 hp1 hq0 hq1
    have hs : (houseD p q * t - houseB p q) ^ 2 +
        2 * q * (p - houseY) ^ 2 + 2 * p * (q - houseY) ^ 2 = 0 := by
      simpa [hmax] using hid.symm
    have hpterm : 0 ≤ 2 * q * (p - houseY) ^ 2 := by positivity
    have hqterm : 0 ≤ 2 * p * (q - houseY) ^ 2 := by positivity
    have hcenterterm := sq_nonneg (houseD p q * t - houseB p q)
    have hpterm0 : 2 * q * (p - houseY) ^ 2 = 0 := by
      linarith only [hs, hpterm, hqterm, hcenterterm]
    have hqterm0 : 2 * p * (q - houseY) ^ 2 = 0 := by
      linarith only [hs, hpterm, hqterm, hcenterterm]
    have hcenter0 : (houseD p q * t - houseB p q) ^ 2 = 0 := by
      linarith only [hs, hpterm, hqterm, hcenterterm]
    have hpY : p = houseY := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hpterm0).resolve_left (ne_of_gt (by positivity))))
    have hqY : q = houseY := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hqterm0).resolve_left (ne_of_gt (by positivity))))
    refine ⟨hpY, hqY, ?_⟩
    have hcenter := sub_eq_zero.mp (sq_eq_zero_iff.mp hcenter0)
    rw [hpY, hqY, houseB_witness] at hcenter
    have hstation := congrArg (fun s : ℝ => houseY * s) house_witness_stationary
    have hmul : (houseY * (2 + houseY)) * (t - houseT) = 0 := by
      dsimp [houseD] at hcenter
      nlinarith only [hcenter, hstation]
    have hY : 0 < houseY := houseY_bounds.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt (by positivity)))
  · rintro ⟨rfl, rfl, rfl⟩
    exact houseSide_witness

#print axioms house_polynomial_sos
#print axioms house_global_sos
#print axioms house_upper_from_sos
#print axioms house_scalar_maximum_from_sos
#print axioms house_scalar_equality_iff

end UnifiedPSD.HouseCertificate
