import GraphPoweredRetention
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Scalar analysis of the powered square curve

The scalar functions are the ones appearing in Theorem 4.7. Bounds and
derivative statements are proved on their full real parameter domains.
The graph retention constant is not redefined in this module.
-/

namespace UnifiedPSD.C4Curve

noncomputable section

def U (ρ θ : ℝ) : ℝ := (1 - θ) ^ ρ
def V (ρ θ : ℝ) : ℝ := θ ^ ρ
def J (ρ t θ : ℝ) : ℝ := t * U ρ θ + 2 * t * V ρ θ - 2 * t ^ 2 * (V ρ θ) ^ 2
def radicand (ρ θ : ℝ) : ℝ := (U ρ θ) ^ 2 + 4 * U ρ θ * V ρ θ - 4 * (V ρ θ) ^ 2
def rayDenom (ρ θ : ℝ) : ℝ := U ρ θ + 2 * V ρ θ + Real.sqrt (radicand ρ θ)
def rayTau (ρ θ : ℝ) : ℝ := 2 / rayDenom ρ θ
def etaD (η : ℝ) : ℝ := 1 - 2 * η + 2 * η ^ 2
def etaObjective (ρ η : ℝ) : ℝ := ((etaD η) ^ (1 / ρ) + η ^ (1 / ρ)) ^ ρ

theorem U_pos {ρ θ : ℝ} (hθ : θ ≤ 1 / 2) : 0 < U ρ θ :=
  Real.rpow_pos_of_pos (by linarith) _

theorem V_nonneg {ρ θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ V ρ θ := Real.rpow_nonneg hθ _

theorem V_le_half {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    V ρ θ ≤ 1 / 2 :=
  (Real.rpow_le_self_of_le_one hθ.1 (by linarith [hθ.2]) hρ).trans hθ.2

theorem V_le_U {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    V ρ θ ≤ U ρ θ := Real.rpow_le_rpow hθ.1 (by linarith [hθ.2]) hρ

theorem U_le_one {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    U ρ θ ≤ 1 := Real.rpow_le_one (by linarith [hθ.2]) (by linarith [hθ.1]) hρ

theorem radicand_ge_sq {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    (U ρ θ) ^ 2 ≤ radicand ρ θ := by
  have hv := V_nonneg (ρ := ρ) hθ.1
  have huv := V_le_U (by linarith : 0 ≤ ρ) hθ
  dsimp [radicand]
  nlinarith [mul_nonneg hv (sub_nonneg.mpr huv)]

theorem radicand_pos {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    0 < radicand ρ θ :=
  (sq_pos_of_pos (U_pos hθ.2)).trans_le (radicand_ge_sq hρ hθ)

theorem sqrt_radicand_bounds {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    U ρ θ ≤ Real.sqrt (radicand ρ θ) ∧
      Real.sqrt (radicand ρ θ) ≤ U ρ θ + 2 * V ρ θ := by
  have hu := U_pos (ρ := ρ) hθ.2
  have hv := V_nonneg (ρ := ρ) hθ.1
  have hr := radicand_pos hρ hθ
  have hs := Real.sq_sqrt hr.le
  have hn := Real.sqrt_nonneg (radicand ρ θ)
  constructor
  · nlinarith [radicand_ge_sq hρ hθ]
  · have hd : radicand ρ θ = (U ρ θ) ^ 2 + 4 * U ρ θ * V ρ θ - 4 * (V ρ θ) ^ 2 := rfl
    nlinarith [sq_nonneg (V ρ θ)]

theorem rayDenom_pos {ρ θ : ℝ} (_hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    0 < rayDenom ρ θ := by
  have hu := U_pos (ρ := ρ) hθ.2
  have hv := V_nonneg (ρ := ρ) hθ.1
  have hs := Real.sqrt_nonneg (radicand ρ θ)
  dsimp [rayDenom]
  linarith

theorem J_strictMono_factor {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    StrictMonoOn (fun t => J ρ t θ) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hu := U_pos (ρ := ρ) hθ.2
  have hv := V_nonneg (ρ := ρ) hθ.1
  have hvh := V_le_half hρ hθ
  have hcoef : 0 < U ρ θ + 2 * V ρ θ - 2 * (V ρ θ) ^ 2 * (s + t) := by
    have h1 : 0 ≤ 2 * V ρ θ - 4 * (V ρ θ) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left (show s + t ≤ 2 by linarith [hs.2, ht.2])
      (show 0 ≤ 2 * (V ρ θ) ^ 2 by positivity)
    linarith
  have hp := mul_pos (sub_pos.mpr hst) hcoef
  dsimp [J]
  nlinarith

theorem J_strictAnti_exponent {ρ σ t θ : ℝ} (hρ : 1 ≤ ρ) (hρσ : ρ < σ)
    (ht : t ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Ioc 0 (1 / 2)) : J σ t θ < J ρ t θ := by
  have hu : U σ θ < U ρ θ := Real.rpow_lt_rpow_of_exponent_gt
    (by linarith [hθ.2]) (by linarith [hθ.1]) hρσ
  have hv : V σ θ ≤ V ρ θ := Real.rpow_le_rpow_of_exponent_ge hθ.1
    (by linarith [hθ.2]) hρσ.le
  have hv₀ := V_nonneg (ρ := σ) hθ.1.le
  have hv₁ := V_nonneg (ρ := ρ) hθ.1.le
  have hvh := V_le_half hρ ⟨hθ.1.le, hθ.2⟩
  have hsum : t * (V ρ θ + V σ θ) ≤ 1 := by
    have hs : V ρ θ + V σ θ ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hs ht.1.le).trans (by simpa using ht.2)
  have hd : 0 ≤ 2 * t * (V ρ θ - V σ θ) * (1 - t * (V ρ θ + V σ θ)) :=
    mul_nonneg (mul_nonneg (by linarith [ht.1]) (sub_nonneg.mpr hv)) (sub_nonneg.mpr hsum)
  have hstrict := mul_lt_mul_of_pos_left hu ht.1
  dsimp [J]
  nlinarith

theorem J_zero {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) : J ρ t 0 = t := by
  simp [J, U, V, Real.zero_rpow hρ]

theorem rayDenom_zero {ρ : ℝ} (hρ : ρ ≠ 0) : rayDenom ρ 0 = 2 := by
  norm_num [rayDenom, radicand, U, V, Real.zero_rpow hρ]

theorem rayTau_zero {ρ : ℝ} (hρ : ρ ≠ 0) : rayTau ρ 0 = 1 := by
  rw [rayTau, rayDenom_zero hρ]
  norm_num

theorem rayTau_pos {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    0 < rayTau ρ θ := div_pos (by norm_num) (rayDenom_pos hρ hθ)

theorem J_factorization {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2))
    (t : ℝ) : 1 - J ρ t θ =
      (1 - t * rayDenom ρ θ / 2) *
        (1 - t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) / 2) := by
  have hs := Real.sq_sqrt (radicand_pos hρ hθ).le
  dsimp [J, rayDenom, radicand] at *
  have hm := congrArg (fun x : ℝ => t ^ 2 * x) hs
  nlinarith [hm]

theorem rayTau_boundary {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    J ρ (rayTau ρ θ) θ = 1 := by
  have hf := J_factorization hρ hθ (rayTau ρ θ)
  have hz : 1 - rayTau ρ θ * rayDenom ρ θ / 2 = 0 := by
    dsimp [rayTau]
    field_simp [(rayDenom_pos hρ hθ).ne']
    ring
  rw [hz, zero_mul] at hf
  linarith

theorem rayTau_V_le_half {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    rayTau ρ θ * V ρ θ ≤ 1 / 2 := by
  have hd := rayDenom_pos hρ hθ
  have hs := (sqrt_radicand_bounds hρ hθ).1
  have huv := V_le_U (by linarith : 0 ≤ ρ) hθ
  have h4 : 4 * V ρ θ ≤ rayDenom ρ θ := by dsimp [rayDenom]; linarith
  dsimp [rayTau]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith

theorem boundary_eq_rayTau {ρ θ t : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) (ht : 0 ≤ t)
    (htv : t * V ρ θ ≤ 1 / 2) (hJ : J ρ t θ = 1) : t = rayTau ρ θ := by
  have hs := (sqrt_radicand_bounds hρ hθ).1
  have hm : t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (show U ρ θ + 2 * V ρ θ -
      Real.sqrt (radicand ρ θ) ≤ 2 * V ρ θ by linarith) ht
    nlinarith
  have hp : 0 < 1 - t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) / 2 := by
    linarith
  have hf := J_factorization hρ hθ t
  rw [hJ, sub_self] at hf
  have hz : 1 - t * rayDenom ρ θ / 2 = 0 :=
    (mul_eq_zero.mp hf.symm).resolve_right hp.ne'
  rw [rayTau, eq_div_iff (rayDenom_pos hρ hθ).ne']
  linarith

/-- The smaller quadratic root controls every factor in the allowed interval. -/
theorem J_le_one_iff_factor_le_rayTau {ρ θ t : ℝ} (hρ : 1 ≤ ρ)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) (ht : t ∈ Set.Icc 0 1) :
    J ρ t θ ≤ 1 ↔ t ≤ rayTau ρ θ := by
  have hu := U_pos (ρ := ρ) hθ.2
  have hv := V_nonneg (ρ := ρ) hθ.1
  have hvh := V_le_half hρ hθ
  obtain ⟨hsl, hsu⟩ := sqrt_radicand_bounds hρ hθ
  have hden := rayDenom_pos hρ hθ
  have hsq := Real.sq_sqrt (radicand_pos hρ hθ).le
  have hm₀ : 0 ≤ U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ) := by linarith
  have hm₁ : U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ) ≤ 1 := by linarith
  have htm : t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hm₁ ht.1).trans (by simpa using ht.2)
  have hpos : 0 < 1 - t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) / 2 := by
    linarith
  have hfactor : 1 - J ρ t θ =
      (1 - t * rayDenom ρ θ / 2) *
        (1 - t * (U ρ θ + 2 * V ρ θ - Real.sqrt (radicand ρ θ)) / 2) := by
    dsimp [J, rayDenom, radicand] at *
    have hm := congrArg (fun x : ℝ => t ^ 2 * x) hsq
    nlinarith [hm]
  rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_right hpos]
  rw [rayTau, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem continuous_rayDenom_clamped :
    Continuous (fun p : ℝ × ℝ => rayDenom (max p.1 1) p.2) := by
  have he : Continuous (fun p : ℝ × ℝ => max p.1 1) := continuous_fst.max continuous_const
  have hU : Continuous (fun p : ℝ × ℝ => U (max p.1 1) p.2) :=
    (continuous_const.sub continuous_snd).rpow he (fun p => Or.inr (by
      have h := le_max_right p.1 (1 : ℝ); linarith))
  have hV : Continuous (fun p : ℝ × ℝ => V (max p.1 1) p.2) :=
    continuous_snd.rpow he (fun p => Or.inr (by
      have h := le_max_right p.1 (1 : ℝ); linarith))
  dsimp [rayDenom, radicand]
  exact (hU.add (continuous_const.mul hV)).add
    (Real.continuous_sqrt.comp ((hU.pow 2).add ((continuous_const.mul hU).mul hV) |>.sub
      (continuous_const.mul (hV.pow 2))))

end

end UnifiedPSD.C4Curve
