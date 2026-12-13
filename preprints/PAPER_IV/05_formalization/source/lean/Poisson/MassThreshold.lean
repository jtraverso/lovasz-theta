module
public import Poisson.FinalConstruction

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

private theorem thin_coefficient (k : ℕ) {a ν q : ℝ}
    (ha : 0 ≤ a) (hν : a ≤ ν) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    a - k*ν*(1-q) ≤ a*q^k := by
  have first := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (by linarith : -1 ≤ q) k) ha
  have second := mul_le_mul_of_nonneg_right hν
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hq'))
  linarith only [first, second]

/-- Decreasing mass and rescaling the test at its original mean compares the
two canonical hitting polynomials coefficient by coefficient. -/
theorem eight_layer_ray_thinning {ν q u : ℝ} (h3 : 3 ≤ ν) (h4 : ν ≤ 4)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : 0 ≤ u) :
    eightLayerRay (q*ν) u ≤ eightLayerRay ν (q*u) := by
  have h₂ := mul_le_mul_of_nonneg_right
    (thin_coefficient 2 (a:=2*ν-4) (ν:=ν) (by linarith) (by linarith) hq hq') (sq_nonneg u)
  have h₃ := mul_le_mul_of_nonneg_right
    (thin_coefficient 3 (a:=3*ν-8) (ν:=ν) (by linarith) (by linarith) hq hq') (pow_nonneg hu 3)
  have h₄ := mul_le_mul_of_nonneg_right
    (thin_coefficient 4 (a:=4*ν-12) (ν:=ν) (by linarith) (by linarith) hq hq') (pow_nonneg hu 4)
  unfold eightLayerRay
  linear_combination (3/70:ℝ)*h₂ + (1/105:ℝ)*h₃ + (1/420:ℝ)*h₄

/-- On the entire three-to-four interval, uniform marginal feasibility has a
unique attained threshold. The displayed scalar test is equivalent to the
finite matching-law criterion in `eight_uniform_mass_criterion`. -/
theorem eight_uniform_feasible_mass_threshold :
    ∃! θ : ℝ, 3 ≤ θ ∧ θ ≤ 4 ∧ ∀ μ : ℝ, 3 ≤ μ → μ ≤ 4 →
      ((∀ u : ℝ, 0 ≤ u →
          1+μ*u/7+(3*μ-6)*u^2/35+(3*μ-8)*u^3/105+(μ-3)*u^4/105 ≤ Real.exp (μ*u/7)) ↔
        μ ≤ θ) := by
  let good := fun μ : ℝ => ∀ u : ℝ, 0 ≤ u → eightLayerRay μ u ≤ Real.exp (μ*u/7)
  let S : Set ℝ := {μ | 3 ≤ μ ∧ μ ≤ 4 ∧ good μ}
  have downward {μ ν : ℝ} (hμ : 3 ≤ μ) (hμν : μ ≤ ν) (h4 : ν ≤ 4) (h : good ν) : good μ := by
    have hν : 0 < ν := by linarith
    let q := μ/ν
    have hq : 0 ≤ q := div_nonneg (by linarith) hν.le
    have hq' : q ≤ 1 := (div_le_one hν).mpr hμν
    have eq : q*ν = μ := div_mul_cancel₀ _ hν.ne'
    intro u hu
    have hc := eight_layer_ray_thinning (hμ.trans hμν) h4 hq hq' hu
    rw [eq] at hc
    exact hc.trans (by simpa only [←mul_left_comm q ν u, ←mul_assoc, eq] using h _ (mul_nonneg hq hu))
  have heq : S = Set.Icc (3:ℝ) 4 ∩ ⋂ (u : ℝ) (_ : 0 ≤ u),
      {μ : ℝ | eightLayerRay μ u ≤ Real.exp (μ*u/7)} := by
    ext μ
    simp [S,good,and_assoc]
  have closed : IsClosed S := by
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le (by unfold eightLayerRay; fun_prop) (by fun_prop))
  have nonempty : S.Nonempty := ⟨10788/3313, by norm_num, by norm_num, eight_improved_layer_ray⟩
  have bounded : BddAbove S := ⟨4,fun _ h => h.2.1⟩
  let θ := sSup S
  have hθ : θ ∈ S := closed.csSup_mem nonempty bounded
  have maxθ {μ : ℝ} (h : μ ∈ S) : μ ≤ θ := le_csSup bounded h
  change ∃! θ : ℝ, 3 ≤ θ ∧ θ ≤ 4 ∧ ∀ μ : ℝ, 3 ≤ μ → μ ≤ 4 → (good μ ↔ μ ≤ θ)
  refine ⟨θ, ⟨hθ.1,hθ.2.1, fun μ hμ h4 =>
    ⟨fun h => maxθ ⟨hμ,h4,h⟩,fun h => downward hμ h hθ.2.1 hθ.2.2⟩⟩,?_⟩
  rintro t ⟨h3t,h4t,ht⟩
  exact le_antisymm (maxθ ⟨h3t,h4t,(ht t h3t h4t).2 le_rfl⟩)
    ((ht θ hθ.1 hθ.2.1).1 hθ.2.2)

end PoissonRoute
