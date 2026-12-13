module
public import Poisson.Analytic

@[expose] public section
namespace PoissonRoute

/-- The four-vertex scalar test on the upper layer, with equality only at zero. -/
theorem four_layer_optimal_mass {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    ((∀ t : ℝ, 0 ≤ t → 1 + m*t/3 + (m-1)*t^2/3 ≤ Real.exp (m*t/3)) ↔
      m ≤ 3 - Real.sqrt 3) ∧
    (m ≤ 3 - Real.sqrt 3 →
      ∀ t : ℝ, 0 < t → 1 + m*t/3 + (m-1)*t^2/3 < Real.exp (m*t/3)) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have factor : 0 < 3 - m + Real.sqrt 3 := by linarith
  have quad : (m-1)/3 ≤ (m/3)^2/2 ↔ m ≤ 3 - Real.sqrt 3 := by
    constructor
    · intro hc
      by_contra! h
      nlinarith [mul_neg_of_neg_of_pos (by linarith : 3 - m - Real.sqrt 3 < 0) factor]
    · intro h
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 - m - Real.sqrt 3) factor.le]
  have pos (hc : m ≤ 3 - Real.sqrt 3) (t : ℝ) (ht : 0 < t) :
      1 + m*t/3 + (m-1)*t^2/3 < Real.exp (m*t/3) := by
    have hx : 0 < m*t/3 := by positivity
    have htaylor := Real.sum_le_exp_of_nonneg hx.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at htaylor
    have hmul := mul_le_mul_of_nonneg_right (quad.mpr hc) (sq_nonneg t)
    nlinarith only [htaylor, hmul, pow_pos hx 3]
  refine ⟨⟨?_, ?_⟩, pos⟩
  · intro h
    apply quad.mp
    by_contra! hex
    obtain ⟨t, ht, hlt⟩ := positive_test_of_second_excess (m/3) ((m-1)/3) (by positivity) hex
    have := h t ht.le
    ring_nf at hlt this
    linarith
  · intro hc t ht
    rcases ht.eq_or_lt with h | h
    · subst t
      simp
    · exact (pos hc t h).le

end PoissonRoute
