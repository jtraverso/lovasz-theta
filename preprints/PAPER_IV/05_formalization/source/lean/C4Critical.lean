import C4StrictCurve
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Critical-point control for the square's exact scalar objective -/

namespace UnifiedPSD.C4Critical

open C4Curve C4PoweredCurve C4StrictCurve

noncomputable section

def ell (ρ t θ : ℝ) : ℝ :=
  (ρ - 1) * (Real.log (1 - θ) - Real.log θ) - Real.log (2 * (1 - 2 * t * V ρ θ))

def N (ρ t θ : ℝ) : ℝ := 2 * t * V ρ θ * (2 * ρ - 1 - ρ * θ) - (ρ - 1)

theorem log_factor_pos {ρ t θ : ℝ} (hρ : 1 ≤ ρ) (ht : t ∈ Set.Ioc 0 1)
    (hθ : θ ∈ Set.Ioo 0 (1 / 2)) : 0 < 1 - 2 * t * V ρ θ := by
  have hv : V ρ θ ≤ θ := Real.rpow_le_self_of_le_one hθ.1.le
    (by linarith [hθ.2]) hρ
  have hv₀ := V_nonneg (ρ := ρ) hθ.1.le
  have htv : t * V ρ θ ≤ V ρ θ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hv₀
  linarith [hθ.2]

theorem hasDerivAt_V {ρ θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (V ρ) (ρ * θ ^ (ρ - 1)) θ := by
  change HasDerivAt (fun x : ℝ => x ^ ρ) _ θ
  simpa only [id_eq, one_mul] using (hasDerivAt_id θ).rpow_const (p := ρ) (Or.inl hθ.ne')

theorem hasDerivAt_U {ρ θ : ℝ} (hθ : θ < 1) :
    HasDerivAt (U ρ) (-ρ * (1 - θ) ^ (ρ - 1)) θ := by
  change HasDerivAt (fun x : ℝ => (1 - x) ^ ρ) _ θ
  convert ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).rpow_const
    (p := ρ) (Or.inl (by linarith : 1 - θ ≠ 0)) using 1 <;> simp

theorem hasDerivAt_J {ρ t θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    HasDerivAt (J ρ t)
      (t * ρ * (-(1 - θ) ^ (ρ - 1) +
        2 * θ ^ (ρ - 1) * (1 - 2 * t * V ρ θ))) θ := by
  have hu := hasDerivAt_U (ρ := ρ) (by linarith [hθ.2])
  have hv := hasDerivAt_V (ρ := ρ) hθ.1
  convert ((hu.const_mul t).add (hv.const_mul (2 * t))).sub
    ((hv.pow 2).const_mul (2 * t ^ 2)) using 1
  · funext x
    dsimp [J]
  · ring

theorem hasDerivAt_N {ρ t θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (N ρ t)
      (2 * t * ρ * θ ^ (ρ - 1) * (2 * ρ - 1 - (ρ + 1) * θ)) θ := by
  have hv := hasDerivAt_V (ρ := ρ) hθ
  have hd : HasDerivAt (fun x : ℝ => 2 * ρ - 1 - ρ * x) (-ρ) θ := by
    convert (hasDerivAt_const θ (2 * ρ - 1)).sub ((hasDerivAt_id θ).const_mul ρ) using 1
    · rfl
    · ring
  convert ((hv.const_mul (2 * t)).mul hd).sub_const (ρ - 1) using 1
  · rfl
  · rw [Real.rpow_sub_one hθ.ne']
    dsimp [V]
    field_simp
    ring

theorem deriv_N_pos {ρ t θ : ℝ} (hρ : 1 < ρ) (ht : 0 < t)
    (hθ : θ ∈ Set.Ioo 0 (1 / 2)) : 0 < deriv (N ρ t) θ := by
  rw [(hasDerivAt_N hθ.1).deriv]
  have hlast : 0 < 2 * ρ - 1 - (ρ + 1) * θ := by
    have hm := mul_lt_mul_of_pos_left hθ.2 (show 0 < ρ + 1 by linarith)
    nlinarith
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos hθ.1 _)) hlast

theorem N_strictMono {ρ t : ℝ} (hρ : 1 < ρ) (ht : 0 < t) :
    StrictMonoOn (N ρ t) (Set.Ioo 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) (1 / 2))
  · intro θ hθ
    exact (hasDerivAt_N hθ.1).continuousAt.continuousWithinAt
  · intro θ hθ
    exact deriv_N_pos hρ ht (by simpa only [interior_Ioo] using hθ)

theorem hasDerivAt_ell {ρ t θ : ℝ} (hρ : 1 < ρ) (ht : t ∈ Set.Ioc 0 1)
    (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    HasDerivAt (ell ρ t)
      (N ρ t θ / (θ * (1 - θ) * (1 - 2 * t * V ρ θ))) θ := by
  have hθ₁ : 1 - θ ≠ 0 := by linarith [hθ.2]
  have hL := log_factor_pos hρ.le ht hθ
  have hv := hasDerivAt_V (ρ := ρ) hθ.1
  have hlog₁ := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).log hθ₁
  have hlog₂ := (hasDerivAt_id θ).log hθ.1.ne'
  have hlog₃ := (((hasDerivAt_const θ (1 : ℝ)).sub (hv.const_mul (2 * t))).const_mul 2).log
    (show 2 * (1 - 2 * t * V ρ θ) ≠ 0 by positivity)
  convert ((hlog₁.sub hlog₂).const_mul (ρ - 1)).sub hlog₃ using 1
  · rfl
  · rw [Real.rpow_sub_one hθ.1.ne']
    dsimp [N, V] at *
    field_simp [hθ.1.ne', hθ₁, hL.ne']
    ring

theorem deriv_J_eq_zero_iff_ell_zero {ρ t θ : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    deriv (J ρ t) θ = 0 ↔ ell ρ t θ = 0 := by
  have hA : 0 < (1 - θ) ^ (ρ - 1) := Real.rpow_pos_of_pos (by linarith [hθ.2]) _
  have hB : 0 < θ ^ (ρ - 1) * (2 * (1 - 2 * t * V ρ θ)) :=
    mul_pos (Real.rpow_pos_of_pos hθ.1 _) (mul_pos (by norm_num) (log_factor_pos hρ.le ht hθ))
  have he : ell ρ t θ = Real.log ((1 - θ) ^ (ρ - 1)) -
      Real.log (θ ^ (ρ - 1) * (2 * (1 - 2 * t * V ρ θ))) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hθ.1 _).ne'
      (mul_ne_zero (by norm_num) (log_factor_pos hρ.le ht hθ).ne'),
      Real.log_rpow (by linarith [hθ.2]), Real.log_rpow hθ.1]
    dsimp [ell]
    ring
  rw [(hasDerivAt_J hθ).deriv, he, sub_eq_zero]
  constructor
  · intro hz
    have hcoef : t * ρ ≠ 0 := mul_ne_zero ht.1.ne' (by linarith)
    have hh := (mul_eq_zero.mp hz).resolve_left hcoef
    apply congrArg Real.log
    nlinarith
  · intro hh
    have heq := Real.log_injOn_pos hA hB hh
    rw [heq]
    ring

theorem deriv_ell_eq_zero_iff_N_zero {ρ t θ : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Set.Ioc 0 1) (hθ : θ ∈ Set.Ioo 0 (1 / 2)) :
    deriv (ell ρ t) θ = 0 ↔ N ρ t θ = 0 := by
  rw [(hasDerivAt_ell hρ ht hθ).deriv, div_eq_zero_iff]
  have hd : θ * (1 - θ) * (1 - 2 * t * V ρ θ) ≠ 0 := by
    have hL := log_factor_pos hρ.le ht hθ
    have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
    exact mul_ne_zero (mul_ne_zero hθ.1.ne' hθ₁.ne') hL.ne'
  simp only [hd, or_false]

/-- There cannot be three distinct interior critical points. This is the
global consequence of the strictly increasing numerator N in (4.12). -/
theorem no_three_critical_points {ρ t a b c : ℝ} (hρ : 1 < ρ)
    (ht : t ∈ Set.Ioc 0 1) (ha : a ∈ Set.Ioo 0 (1 / 2))
    (hc : c ∈ Set.Ioo 0 (1 / 2)) (hab : a < b) (hbc : b < c)
    (hda : deriv (J ρ t) a = 0) (hdb : deriv (J ρ t) b = 0)
    (hdc : deriv (J ρ t) c = 0) : False := by
  have hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_trans ha.1 hab, lt_trans hbc hc.2⟩
  have hella := (deriv_J_eq_zero_iff_ell_zero hρ ht ha).mp hda
  have hellb := (deriv_J_eq_zero_iff_ell_zero hρ ht hb).mp hdb
  have hellc := (deriv_J_eq_zero_iff_ell_zero hρ ht hc).mp hdc
  have hcont : ContinuousOn (ell ρ t) (Set.Ioo 0 (1 / 2)) := fun θ hθ =>
    (hasDerivAt_ell hρ ht hθ).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_zero hab
    (hcont.mono (by intro x hx; exact ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩))
    (hella.trans hellb.symm)
  obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero hbc
    (hcont.mono (by intro y hy; exact ⟨lt_of_lt_of_le hb.1 hy.1, lt_of_le_of_lt hy.2 hc.2⟩))
    (hellb.trans hellc.symm)
  have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩
  have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_trans hb.1 hy.1, lt_trans hy.2 hc.2⟩
  have hn := N_strictMono hρ ht.1 hx' hy' (lt_trans hx.2 hy.1)
  rw [(deriv_ell_eq_zero_iff_N_zero hρ ht hx').mp hdx,
    (deriv_ell_eq_zero_iff_N_zero hρ ht hy').mp hdy] at hn
  exact (lt_irrefl 0) hn

end

end UnifiedPSD.C4Critical
