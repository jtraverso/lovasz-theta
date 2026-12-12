module
public import Mathlib

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

theorem poisson_sum_upper {Z : ℝ} {c : ℕ → ℝ} {x : ℝ} (n : ℕ)
    (hx : 0 ≤ x) (hz : Z ≤ ∑ i ∈ Finset.range n, c i)
    (hc : ∀ i ∈ Finset.range n, c i ≤ x ^ i / (i.factorial : ℝ)) :
    Z ≤ Real.exp x :=
  hz.trans ((Finset.sum_le_sum hc).trans (Real.sum_le_exp_of_nonneg hx n))

/-- A strictly excessive quadratic coefficient gives a positive test witnessing
    failure of the exponential bound. The proof uses an explicit cubic remainder. -/
theorem positive_test_of_second_excess (m c : ℝ)
    (hm : 0 ≤ m) (hc : m ^ 2 / 2 < c) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (m*t) < 1 + m*t + c*t^2 := by
  let g := c - m^2 / 2
  have hg : 0 < g := sub_pos.mpr hc
  have d1 : 0 < m + 1 := by linarith
  have d2 : 0 < m^3 + 1 := by positivity
  let t := min (1/(m+1)) (g/(m^3+1))
  have ht : 0 < t := lt_min (div_pos zero_lt_one d1) (div_pos hg d2)
  have ha : t * (m+1) ≤ 1 := (le_div_iff₀ d1).mp (min_le_left _ _)
  have hb : t * (m^3+1) ≤ g := (le_div_iff₀ d2).mp (min_le_right _ _)
  have hmt : 0 ≤ m*t := mul_nonneg hm ht.le
  have hmt1 : m*t ≤ 1 := by linarith [show t*(m+1) = m*t+t by ring]
  have hsmall : m^3*t < g := by linarith [show t*(m^3+1) = m^3*t+t by ring]
  have htail := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos ht)
  have hE := Real.exp_bound' (n := 3) hmt hmt1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hE
  refine ⟨t, ht, ?_⟩
  dsimp [g] at htail
  nlinarith [show 0 ≤ (m*t)^3 by positivity]

theorem second_coefficient_necessary (Z : ℝ → ℝ) (m c : ℝ) (hm : 0 ≤ m)
    (hquad : ∀ t : ℝ, 0 < t → 1 + m*t + c*t^2 ≤ Z t)
    (hZ : ∀ t : ℝ, 0 < t → Z t ≤ Real.exp (m*t)) :
    c ≤ m^2 / 2 := by
  by_contra! h
  obtain ⟨t, ht, he⟩ := positive_test_of_second_excess m c hm h
  exact (not_lt_of_ge ((hquad t ht).trans (hZ t ht))) he

end PoissonRoute
