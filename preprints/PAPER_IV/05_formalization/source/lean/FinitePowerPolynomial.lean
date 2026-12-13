import PositiveContactCompact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform local and tail estimates for a polynomial with continuous parameters. -/

open scoped BigOperators
namespace UnifiedPSD.FinitePowerPolynomial
open Set

noncomputable def value (n : ℕ) (c : ℝ → ℕ → ℝ) (m t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), c m j * t ^ j

noncomputable def first (n : ℕ) (c : ℝ → ℕ → ℝ) (m t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), c m j * (j : ℝ) * t ^ (j - 1)

noncomputable def second (n : ℕ) (c : ℝ → ℕ → ℝ) (m t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), c m j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * t ^ (j - 2)

theorem value_derivative (n : ℕ) (c : ℝ → ℕ → ℝ) (m t : ℝ) :
    HasDerivAt (value n c m) (first n c m t) t := by
  unfold value first
  apply HasDerivAt.fun_sum
  intro j _
  convert ((hasDerivAt_id t).pow j).const_mul (c m j) using 1 <;> simp
  ring

theorem first_derivative (n : ℕ) (c : ℝ → ℕ → ℝ) (m t : ℝ) :
    HasDerivAt (first n c m) (second n c m t) t := by
  unfold first second
  apply HasDerivAt.fun_sum
  intro j _
  convert ((hasDerivAt_id t).pow (j - 1)).const_mul (c m j * (j : ℝ)) using 1 <;>
    simp [Nat.sub_sub]
  ring

theorem value_zero (n : ℕ) (c : ℝ → ℕ → ℝ) (m : ℝ) :
    value n c m 0 = c m 0 := by
  simp [value, zero_pow_eq]

theorem first_zero {n : ℕ} (hn : 1 ≤ n) (c : ℝ → ℕ → ℝ) (m : ℝ) :
    first n c m 0 = c m 1 := by
  unfold first
  rw [Finset.sum_eq_single 1]
  · norm_num
  · intro j _ hj
    rcases j with _ | j
    · simp
    · have hjp : 0 < j := by omega
      simp [Nat.ne_of_gt hjp]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem second_zero {n : ℕ} (hn : 2 ≤ n) (c : ℝ → ℕ → ℝ) (m : ℝ) :
    second n c m 0 = 2 * c m 2 := by
  unfold second
  rw [Finset.sum_eq_single 2]
  · norm_num; ring
  · intro j _ hj
    rcases j with _ | (_ | j)
    · simp
    · simp
    · have hjp : 0 < j := by omega
      simp [Nat.ne_of_gt hjp]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem value_continuous (n : ℕ) (c : ℝ → ℕ → ℝ)
    (hc : ∀ j, Continuous (fun m => c m j)) :
    Continuous (fun p : ℝ × ℝ => value n c p.1 p.2) := by
  unfold value
  fun_prop

theorem second_continuous (n : ℕ) (c : ℝ → ℕ → ℝ)
    (hc : ∀ j, Continuous (fun m => c m j)) :
    Continuous (fun p : ℝ × ℝ => second n c p.1 p.2) := by
  unfold second
  fun_prop

/-- A positive second-order gap gives a common positive interval of domination. -/
theorem uniform_small {n : ℕ} (hn : 2 ≤ n) (c : ℝ → ℕ → ℝ) (a : ℝ → ℝ)
    (hc : ∀ j, Continuous (fun m => c m j)) (ha : Continuous a)
    (hzero : ∀ m, c m 0 = 1) (hone : ∀ m, c m 1 = a m)
    (θ : ℝ) (hgap : 2 * c θ 2 < (a θ) ^ 2) :
    ∃ b δ : ℝ, θ < b ∧ 0 < δ ∧
      ∀ m ∈ Icc θ b, ∀ t ∈ Icc 0 δ,
        value n c m t ≤ Real.exp (a m * t) := by
  let F := fun m t => Real.exp (a m * t) - value n c m t
  let F₁ := fun m t => a m * Real.exp (a m * t) - first n c m t
  let F₂ := fun m t => (a m) ^ 2 * Real.exp (a m * t) - second n c m t
  obtain ⟨b, δ, hb, hδ, hh⟩ := PositiveContactCompact.uniform_small_nonneg F F₁ F₂ θ
    (by intro m; simp [F, value_zero, hzero])
    (by intro m; simp [F₁, first_zero (by omega : 1 ≤ n), hone])
    (by
      intro m t
      have he := (((hasDerivAt_id t).const_mul (a m)).exp).sub (value_derivative n c m t)
      convert he using 1
      · rfl
      · dsimp [F₁]; ring)
    (by
      intro m t
      have he := ((((hasDerivAt_id t).const_mul (a m)).exp).const_mul (a m)).sub
        (first_derivative n c m t)
      convert he using 1
      · rfl
      · dsimp [F₂]; ring)
    (by
      have hs := second_continuous n c hc
      dsimp [F₂]
      fun_prop)
    (by simpa [F₂, second_zero hn] using sub_pos.mpr hgap)
  exact ⟨b, δ, hb, hδ, fun m hm t ht => sub_nonneg.mp (hh m hm t ht)⟩

/-- On a compact parameter interval, a positive exponential rate dominates
all coefficients of a fixed-degree polynomial uniformly at infinity. -/
theorem uniform_large (n : ℕ) (c : ℝ → ℕ → ℝ) (a : ℝ → ℝ)
    (hc : ∀ j, Continuous (fun m => c m j)) (θ b α : ℝ)
    (hθb : θ ≤ b) (hα : 0 < α) (ha : ∀ m ∈ Icc θ b, α ≤ a m) :
    ∃ T : ℝ, 0 < T ∧ ∀ m ∈ Icc θ b, ∀ t, T ≤ t →
      value n c m t ≤ Real.exp (a m * t) := by
  let C := fun m => ∑ j ∈ Finset.range (n + 1), |c m j|
  have hC : Continuous C := by dsimp [C]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hC.continuousOn
  have hbound : ∀ m ∈ Icc θ b, C m ≤ M := fun m hm => hM ⟨m, hm, rfl⟩
  have hM0 : 0 ≤ M := (Finset.sum_nonneg (fun j _ => abs_nonneg (c θ j))).trans
    (hbound θ ⟨le_rfl, hθb⟩)
  let k := α ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨max 1 (M / k), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro m hm t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  have hMt : M ≤ k * t := by
    have hh := (le_max_right 1 (M / k)).trans ht
    exact (div_le_iff₀ hk).mp hh |>.trans_eq (mul_comm t k)
  calc
    value n c m t ≤ C m * t ^ n := by
      unfold value C
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht0 j)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by simpa using hj)) (abs_nonneg _))
    _ ≤ M * t ^ n := mul_le_mul_of_nonneg_right (hbound m hm) (pow_nonneg ht0 n)
    _ ≤ (k * t) * t ^ n := mul_le_mul_of_nonneg_right hMt (pow_nonneg ht0 n)
    _ = (α * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by dsimp [k]; rw [mul_pow, pow_succ]; ring
    _ ≤ Real.exp (α * t) := Real.pow_div_factorial_le_exp (α * t) (mul_nonneg hα.le ht0) (n + 1)
    _ ≤ Real.exp (a m * t) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ha m hm) ht0)

end UnifiedPSD.FinitePowerPolynomial
