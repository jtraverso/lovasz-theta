module
public import Poisson.Analytic
public import Poisson.Threshold

@[expose] public section
open scoped BigOperators
namespace PoissonRoute

noncomputable def profilePolynomial (B : ℕ → ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (s+1),
    (s.choose r : ℝ) * u^r / ∏ i ∈ Finset.range r, B i

private theorem falling_prod (s r : ℕ) (hr : r ≤ s) :
    (∏ i ∈ Finset.range r, ((s : ℝ) - i)) =
      (r.factorial : ℝ) * (s.choose r : ℝ) := by
  calc
    _ = ∏ i ∈ Finset.range r, ((s-i : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (show i ≤ s by have := Finset.mem_range.mp hi; omega)]
    _ = ((s.descFactorial r : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      norm_cast
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rfl

theorem profilePolynomial_upper {B : ℕ → ℝ} {s : ℕ} {u : ℝ}
    (h0 : 0 < B 0) (hpos : ∀ i < s, 0 < B i)
    (hu : 0 ≤ u) (h : FactorialBound B s) :
    profilePolynomial B s u ≤ Real.exp ((s : ℝ) / B 0 * u) := by
  unfold profilePolynomial
  apply poisson_sum_upper (s+1) (by positivity) (le_refl _)
  intro r hr
  have hrs : r ≤ s := by have := Finset.mem_range.mp hr; omega
  have hprod : 0 < ∏ i ∈ Finset.range r, B i := Finset.prod_pos fun i hi =>
    hpos i (by have := Finset.mem_range.mp hi; omega)
  have hfac : (0:ℝ) < r.factorial := by positivity
  have hcut := h r hrs
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    falling_prod s r hrs] at hcut
  have hp : (0:ℝ) < (B 0)^r := pow_pos h0 r
  have hcoeff : (s.choose r : ℝ) / (∏ i ∈ Finset.range r, B i) ≤
      ((s : ℝ) / B 0)^r / (r.factorial : ℝ) := by
    rw [div_pow]
    apply (div_le_div_iff₀ hprod hfac).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith only [hcut]
  calc
    _ = ((s.choose r : ℝ) / (∏ i ∈ Finset.range r, B i)) * u^r := by ring
    _ ≤ _ := by simpa only [mul_pow] using
      (show ((s.choose r : ℝ) / (∏ i ∈ Finset.range r, B i)) * u^r ≤
          (((s : ℝ)/B 0)^r * u^r) / (r.factorial : ℝ) from
        (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hu r)).trans_eq (by ring))

end PoissonRoute
