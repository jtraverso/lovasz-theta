module
public import Poisson.GeneralMassRay
public import Poisson.GeneralContactAlgebra
@[expose] public section
namespace PoissonRoute

/-- The factorial-moment profile in the deletion parameter and the binomial
profile in the retained mass are the same polynomial, at every order. -/
theorem generalLayerRay_eq_layerProfile (r : ℕ) (m t : ℝ) :
    generalLayerRay r m t = layerProfile r ((r:ℝ)-m) t := by
  unfold generalLayerRay layerProfile
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := by simpa using hj
  have den : (∏ i ∈ Finset.range j, blockProfile 2 r i) =
      ∏ i ∈ Finset.range j, (2*(r:ℝ)-1-2*i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hir : i < r := (Finset.mem_range.mp hi).trans_le hjr
    simp only [blockProfile,Nat.reduceSub,Nat.choose_one_right]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  have num : (∏ i ∈ Finset.range j, ((r:ℝ)-i)) = (j.factorial:ℝ)*(r.choose j:ℝ) := by
    calc
      _ = ∏ i ∈ Finset.range j, ((r-i:ℕ):ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hjr)]
      _ = _ := by exact_mod_cast
        ((Nat.descFactorial_eq_prod_range r j).symm.trans (Nat.descFactorial_eq_factorial_mul_choose r j))
  rw [den,layerMoment,layerBase,Finset.prod_div_distrib,num]
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [eq_div_iff hf]
  ring

/-- The necessary quadratic cap is strict on the top mass interval for every
complete graph with at least six vertices. -/
theorem general_pass_lt_quadratic_bound {r : ℕ} (hr : 3 ≤ r) {m : ℝ}
    (hlo : (r:ℝ)-1 ≤ m) (hhi : m ≤ r)
    (hpass : ∀ t : ℝ, 0 ≤ t → generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1))) :
    m < r-(Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) := by
  have h := layer_mass_lt_quadratic_bound (d:=(r:ℝ)-m) hr (by linarith) (by linarith) (by
    intro t ht
    rw [←generalLayerRay_eq_layerProfile]
    simpa only [sub_sub_cancel,div_mul_eq_mul_div] using hpass t ht.le)
  simpa only [sub_sub_cancel] using h

end PoissonRoute
