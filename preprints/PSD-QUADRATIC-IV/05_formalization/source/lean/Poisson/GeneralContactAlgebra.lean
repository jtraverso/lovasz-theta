module
public import Poisson.Analytic

@[expose] public section
open scoped BigOperators

namespace PoissonRoute

/-- The sign of consecutive normalized coefficients of the two-layer law. -/
def layerSign (r d j : ℝ) : ℝ :=
  r - (2*r-1)*d^2 - d + j*d*(2*d-1)

/-- The disjoint-edge factor before taking account of the possible deletion. -/
noncomputable def layerBase (r : ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((r:ℝ)-i)/(2*r-1-2*i)

/-- The jth factorial coefficient on a perfect test, with deletion probability d. -/
noncomputable def layerMoment (r : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  layerBase r j * (1 - j*d/r)

/-- The perfect-test transform at a common edge activity. -/
noncomputable def layerProfile (r : ℕ) (d t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), layerMoment r d j * t^j / j.factorial

theorem layer_sign_numerator (r d j : ℝ) :
    (2*r-1)*(r-j)*(r-(j+1)*d)-(r-d)*(2*r-1-2*j)*(r-j*d)
      = j*layerSign r d j := by
  unfold layerSign
  ring

theorem layer_moment_difference {r j : ℕ} (hj : j < r) (d : ℝ) :
    (r:ℝ)*(2*r-1)*(2*r-1-2*j)*
      (layerMoment r d (j+1) - ((r:ℝ)-d)/(2*r-1)*layerMoment r d j) =
      layerBase r j*j*layerSign r d j := by
  have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
  have hr : (0:ℝ) < r := by linarith
  have hB : (0:ℝ) < 2*r-1 := by linarith
  have hD : (0:ℝ) < 2*r-1-2*j := by linarith
  have hbase : layerBase r (j+1) = layerBase r j * (((r:ℝ)-j)/(2*r-1-2*j)) :=
    Finset.prod_range_succ _ _
  have clear (a b c u s v w x : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      a*b*c*(u*(s/c)*(1-v/a)-(w/b)*(u*(1-x/a))) =
      u*(b*s*(a-v)-w*c*(a-x)) := by
    field_simp
  unfold layerMoment
  rw [hbase,Nat.cast_add_one,clear _ _ _ _ _ _ _ _ hr.ne' hB.ne' hD.ne']
  rw [layer_sign_numerator]
  ring

theorem layer_sign_at_one_deletion (r j : ℝ) : layerSign r 1 j = j-r := by
  unfold layerSign
  ring

theorem layer_sign_step (r d j : ℝ) :
    layerSign r d (j+1) - layerSign r d j = d*(2*d-1) := by
  unfold layerSign
  ring

theorem layer_sign_strictMono {r d : ℝ} (hd : 1/2 < d) :
    StrictMono (layerSign r d) := by
  intro i j hij
  have h : 0 < (j-i)*(d*(2*d-1)) := by
    apply mul_pos (sub_pos.mpr hij)
    exact mul_pos (by linarith) (by linarith)
  unfold layerSign
  linarith

theorem layer_quadratic_boundary {r d : ℝ} (hr : 2 ≤ r) (hd : 0 ≤ d)
    (h : layerSign r d 1 = 0) : 1/2 < d ∧ d < 1 := by
  have he : r-2*d-(2*r-3)*d^2 = 0 := by
    unfold layerSign at h
    linarith
  constructor
  · by_contra! hle
    have hsq : 0 ≤ (1/2-d)*(1/2+d) := mul_nonneg (by linarith) (by linarith)
    have hp := mul_nonneg (show 0 ≤ 2*r-3 by linarith) hsq
    nlinarith
  · by_contra! hge
    have hsq := mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ d+1 by linarith)
    have hp := mul_nonneg (show 0 ≤ 2*r-3 by linarith) hsq
    nlinarith

private theorem layerBase_pos {r j : ℕ} (hj : j ≤ r) : 0 < layerBase r j := by
  unfold layerBase
  apply Finset.prod_pos
  intro i hi
  have hi' : (i:ℝ)+1 ≤ r := by
    have : i+1 ≤ r := by have := Finset.mem_range.mp hi; omega
    exact_mod_cast this
  exact div_pos (by linarith) (by linarith)

private theorem layerMoment_nonneg {r j : ℕ} (hr : 0 < r) (hj : j ≤ r)
    {d : ℝ} (hd : d ≤ 1) : 0 ≤ layerMoment r d j := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  apply mul_nonneg (layerBase_pos hj).le
  apply sub_nonneg.mpr
  rw [div_le_iff₀ hr',one_mul]
  exact (mul_le_of_le_one_right (by positivity) hd).trans hj'

private theorem layer_diff_scale_pos {r j : ℕ} (hj : j < r) :
    0 < (r:ℝ)*(2*r-1)*(2*r-1-2*j) := by
  have h : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private theorem layer_first_moment {r : ℕ} (hr : 0 < r) (d : ℝ) :
    layerMoment r d 1 = ((r:ℝ)-d)/(2*r-1) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : (0:ℝ) < 2*r-1 := by linarith
  simp [layerMoment,layerBase]
  field_simp

/-- If the quadratic coefficient is exactly Poisson, the cubic is strictly excessive
as soon as the matching has room for three edges. -/
theorem layer_cubic_excess {r : ℕ} (hr : 3 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (h : layerSign r d 1 = 0) :
    let p := ((r:ℝ)-d)/(2*r-1)
    layerMoment r d 2 = p^2 ∧ p^3 < layerMoment r d 3 := by
  dsimp only
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hd' := (layer_quadratic_boundary hr' hd h).1
  have h₂ : 0 < layerSign r d 2 := by
    have hmono := layer_sign_strictMono (r := (r:ℝ)) hd' (show (1:ℝ) < 2 by norm_num)
    linarith
  have ident₁ := layer_moment_difference (r:=r) (j:=1) (by omega) d
  have ident₂ := layer_moment_difference (r:=r) (j:=2) (by omega) d
  norm_num at ident₁ ident₂
  rw [h,mul_zero,layer_first_moment (by omega)] at ident₁
  have hp₁ := layer_diff_scale_pos (r:=r) (j:=1) (by omega)
  have hp₂ := layer_diff_scale_pos (r:=r) (j:=2) (by omega)
  norm_num at hp₁ hp₂
  have hzero := (mul_eq_zero.mp ident₁).resolve_left (ne_of_gt hp₁)
  have heq : layerMoment r d 2 = (((r:ℝ)-d)/(2*r-1))^2 := by
    rw [pow_two]
    exact sub_eq_zero.mp hzero
  refine ⟨heq, ?_⟩
  have hpos : 0 < layerBase r 2 * 2 * layerSign r d 2 :=
    mul_pos (mul_pos (layerBase_pos (by omega)) (by norm_num)) h₂
  rw [← ident₂] at hpos
  have hdiff := pos_of_mul_pos_right hpos hp₂.le
  rw [heq] at hdiff
  nlinarith

/-- A strictly excessive cubic coefficient, after two exact coefficients, gives a
positive activity at which the Poisson bound fails. -/
theorem positive_test_of_third_excess {p c : ℝ} (hp : 0 ≤ p) (hc : p^3/6 < c) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (p*t) < 1+p*t+p^2/2*t^2+c*t^3 := by
  let g := c - p^3/6
  have hg : 0 < g := sub_pos.mpr hc
  have h₁ : 0 < p+1 := by linarith
  have h₂ : 0 < p^4+1 := by positivity
  let t := min (1/(p+1)) (g/(p^4+1))
  have ht : 0 < t := lt_min (div_pos zero_lt_one h₁) (div_pos hg h₂)
  have hs : t*(p+1) ≤ 1 := (le_div_iff₀ h₁).mp (min_le_left _ _)
  have hg' : t*(p^4+1) ≤ g := (le_div_iff₀ h₂).mp (min_le_right _ _)
  have hpt : p*t ≤ 1 := by linarith [show t*(p+1)=p*t+t by ring]
  have hsmall : p^4*t < g := by linarith [show t*(p^4+1)=p^4*t+t by ring]
  have htail := mul_lt_mul_of_pos_right hsmall (pow_pos ht 3)
  have he := Real.exp_bound' (n:=4) (mul_nonneg hp ht.le) hpt (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  refine ⟨t,ht,?_⟩
  dsimp [g] at htail
  nlinarith [show 0 ≤ (p*t)^4 by positivity]

private theorem layerProfile_partial {r k : ℕ} (hr : 0 < r) (hk : k ≤ r+1)
    {d t : ℝ} (hd : d ≤ 1) (ht : 0 ≤ t) :
    (∑ j ∈ Finset.range k, layerMoment r d j*t^j/j.factorial) ≤ layerProfile r d t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
  intro j hj _
  have hj' : j ≤ r := by have := Finset.mem_range.mp hj; omega
  exact div_nonneg (mul_nonneg (layerMoment_nonneg hr hj' hd) (pow_nonneg ht j)) (by positivity)

/-- All ranks of at least three fail the global comparison at the putative bound
obtained by equating the quadratic coefficients. -/
theorem layer_quadratic_boundary_fails {r : ℕ} (hr : 3 ≤ r) {d : ℝ} (hd : 0 ≤ d)
    (h : layerSign r d 1 = 0) :
    ∃ t : ℝ, 0 < t ∧ Real.exp ((((r:ℝ)-d)/(2*r-1))*t) < layerProfile r d t := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hd' := (layer_quadratic_boundary hr' hd h).2.le
  let p := ((r:ℝ)-d)/(2*r-1)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  obtain ⟨h₂,h₃⟩ := layer_cubic_excess hr hd h
  obtain ⟨t,ht,he⟩ := positive_test_of_third_excess (c:=layerMoment r d 3/6) hp (by
    change p^3 < layerMoment r d 3 at h₃
    linarith)
  refine ⟨t, ht, he.trans_le ?_⟩
  have hpart := layerProfile_partial (k:=4) (r:=r) (by omega) (by omega) hd' ht.le
  have hzero : layerMoment r d 0 = 1 := by simp [layerMoment,layerBase]
  change layerMoment r d 2 = p^2 at h₂
  norm_num [Finset.sum_range_succ,Nat.factorial,hzero,layer_first_moment (r:=r) (by omega),h₂] at hpart
  dsimp [p] at *
  linarith

/-- The quadratic inequality is strict for every feasible top-layer law comparison
at rank at least three. -/
theorem layer_strict_quadratic_necessary {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hpass : ∀ t : ℝ, 0 < t → layerProfile r d t ≤ Real.exp ((((r:ℝ)-d)/(2*r-1))*t)) :
    layerSign r d 1 < 0 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  let p := ((r:ℝ)-d)/(2*r-1)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hzero : layerMoment r d 0 = 1 := by simp [layerMoment,layerBase]
  have hsec := second_coefficient_necessary (layerProfile r d) p (layerMoment r d 2/2) hp
    (fun t ht => by
      have hpart := layerProfile_partial (k:=3) (r:=r) (by omega) (by omega) hd' ht.le
      norm_num [Finset.sum_range_succ,Nat.factorial,hzero,layer_first_moment (r:=r) (by omega)] at hpart
      dsimp [p]
      linarith) hpass
  have hdiff : layerMoment r d 2 - p*p ≤ 0 := by linarith [show p*p = p^2 by ring]
  have hscaled := mul_nonpos_of_nonneg_of_nonpos (layer_diff_scale_pos (r:=r) (j:=1) (by omega)).le hdiff
  have ident := layer_moment_difference (r:=r) (j:=1) (by omega) d
  rw [layer_first_moment (by omega)] at ident
  norm_num at ident hscaled
  change ((r:ℝ)*(2*r-1)*(2*r-1-2))*(layerMoment r d 2-p*p) = _ at ident
  rw [ident] at hscaled
  have hle := nonpos_of_mul_nonpos_right hscaled (layerBase_pos (r:=r) (j:=1) (by omega))
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨t,ht,hbad⟩ := layer_quadratic_boundary_fails hr hd he
  exact (not_lt_of_ge (hpass t ht)) hbad

/-- Closed radical form of the strict quadratic mass bound in every rank at least three. -/
theorem layer_mass_lt_quadratic_bound {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hpass : ∀ t : ℝ, 0 < t → layerProfile r d t ≤ Real.exp ((((r:ℝ)-d)/(2*r-1))*t)) :
    (r:ℝ)-d < r-(Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) := by
  have h := layer_strict_quadratic_necessary hr hd hd' hpass
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hD : 0 < (2*(r:ℝ)-3) := by linarith
  have hprod := mul_neg_of_pos_of_neg hD h
  have hs : Real.sqrt (((r:ℝ)-1)*(2*r-1)) < (2*r-3)*d+1 := by
    apply (Real.sqrt_lt' (by linarith [mul_nonneg hD.le hd])).2
    unfold layerSign at hprod
    nlinarith
  have hroot : (Real.sqrt (((r:ℝ)-1)*(2*r-1))-1)/(2*r-3) < d :=
    (div_lt_iff₀ hD).2 (by linarith [mul_comm d (2*(r:ℝ)-3)])
  linarith

end PoissonRoute
