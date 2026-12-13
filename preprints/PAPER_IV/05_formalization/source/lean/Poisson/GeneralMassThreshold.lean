module
public import Poisson.GeneralMassProfile
import all Poisson.GeneralContactAlgebra
import all Poisson.MassThreshold
@[expose] public section
namespace PoissonRoute

private theorem moment_at_one_deletion {r : ℕ} (hr : 2 ≤ r) {j : ℕ} (hj : j ≤ r) :
    layerMoment r 1 j ≤ (((r:ℝ)-1)/(2*r-1))^j := by
  let p := ((r:ℝ)-1)/(2*r-1)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  change layerMoment r 1 j ≤ p^j
  induction j with
  | zero => simp [layerMoment,layerBase]
  | succ j ih =>
    have h := layer_moment_difference (r:=r) (j:=j) (by omega) 1
    rw [layer_sign_at_one_deletion] at h
    have hneg : (j:ℝ)-r ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show j ≤ r by omega))
    have hs : layerMoment r 1 (j+1) ≤ p*layerMoment r 1 j := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right (a := (r:ℝ)*(2*r-1)*(2*r-1-2*j)) _ (layer_diff_scale_pos (by omega))
      rw [show p = ((r:ℝ)-1)/(2*r-1) by rfl,h]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (layerBase_pos (by omega)).le (Nat.cast_nonneg _)) hneg
    exact hs.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih (by omega)) hp)

/-- Deleting exactly one uniformly chosen edge makes the full scalar test feasible. -/
theorem general_one_deletion_feasible {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : 0 ≤ t) :
    generalLayerRay r ((r:ℝ)-1) t ≤ Real.exp (((r:ℝ)-1)*t/(2*r-1)) := by
  rw [generalLayerRay_eq_layerProfile,sub_sub_cancel]
  let p := ((r:ℝ)-1)/(2*r-1)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hh := Real.sum_le_exp_of_nonneg (n:=r+1) (mul_nonneg hp ht)
  rw [show ((r:ℝ)-1)*t/(2*r-1) = p*t by dsimp [p]; ring]
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (moment_at_one_deletion hr (by simpa using hj)) (pow_nonneg ht j)

private theorem general_ray_thinning {r : ℕ} (hr : 2 ≤ r) {n q t : ℝ}
    (hn : (r:ℝ)-1 ≤ n) (hn' : n ≤ r) (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0 ≤ t) :
    generalLayerRay r (q*n) t ≤ generalLayerRay r n (q*t) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold generalLayerRay
  apply Finset.sum_le_sum
  intro j hj
  by_cases he : j=0
  · subst j; simp
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjr : (j:ℝ) ≤ r := by exact_mod_cast (show j ≤ r by simpa using hj)
  have hn0 := sub_nonneg.mpr hn'
  have ha : 0 ≤ (r:ℝ)-j*((r:ℝ)-n) := by
    have h := mul_le_of_le_one_right hj0 (by linarith : (r:ℝ)-n ≤ 1)
    linarith
  have hb : (r:ℝ)-j*((r:ℝ)-n) ≤ n := by
    have h := mul_le_mul_of_nonneg_right hj1 hn0
    linarith
  have h := thin_coefficient j (a:=(r:ℝ)-j*((r:ℝ)-n)) (ν:=n) ha hb hq hq'
  have hc : 1-j*((r:ℝ)-q*n)/r ≤ q^j*(1-j*((r:ℝ)-n)/r) := by
    have heq : 1-j*((r:ℝ)-q*n)/r = ((r:ℝ)-j*((r:ℝ)-q*n))/r := by field_simp
    have heq' : q^j*(1-j*((r:ℝ)-n)/r) = (q^j*((r:ℝ)-j*((r:ℝ)-n)))/r := by field_simp
    rw [heq,heq']
    exact div_le_div_of_nonneg_right (by linarith only [h]) hr'.le
  let D := ∏ i ∈ Finset.range j, blockProfile 2 r i
  have hD : 0 ≤ D := Finset.prod_nonneg fun i _ => by unfold blockProfile; positivity
  have scaled := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (r.choose j:ℝ))) hD) (pow_nonneg ht j)
  dsimp [D] at scaled
  rw [mul_pow]
  exact scaled.trans_eq (by ring)

/-- In every rank there is an attained scalar threshold throughout the top
two matching sizes. No assumption on a numerical contact is required. -/
theorem general_mass_threshold {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Icc ((r:ℝ)-1) (r:ℝ), ∀ m ∈ Set.Icc ((r:ℝ)-1) (r:ℝ),
      ((∀ t : ℝ, 0 ≤ t → generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1))) ↔ m ≤ θ) := by
  let good := fun m : ℝ => ∀ t : ℝ, 0 ≤ t → generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1))
  let S : Set ℝ := Set.Icc ((r:ℝ)-1) (r:ℝ) ∩ ⋂ (t : ℝ) (_ : 0 ≤ t),
    {m : ℝ | generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1))}
  have mem (m : ℝ) : m ∈ S ↔ m ∈ Set.Icc ((r:ℝ)-1) (r:ℝ) ∧ good m := by simp [S,good]
  have H : IsClosed S := isClosed_Icc.inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (by unfold generalLayerRay; fun_prop) (by fun_prop))
  have bottom : (r:ℝ)-1 ∈ S := (mem _).mpr ⟨⟨le_rfl,by linarith⟩,general_one_deletion_feasible hr⟩
  have bounded : BddAbove S := ⟨r,fun _ h => ((mem _).mp h).1.2⟩
  have top := (mem _).mp (H.csSup_mem ⟨_,bottom⟩ bounded)
  refine ⟨sSup S,top.1,fun m hm => ⟨fun h => le_csSup bounded ((mem _).mpr ⟨hm,h⟩),?_⟩⟩
  intro le t ht
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have htop : 0 < sSup S := by linarith only [top.1.1,hr']
  let q := m/sSup S
  have hq : 0 ≤ q := div_nonneg (by linarith only [hm.1,hr']) htop.le
  have hq' : q ≤ 1 := (div_le_one htop).mpr le
  have eq : q*sSup S = m := div_mul_cancel₀ _ htop.ne'
  have h := general_ray_thinning hr top.1.1 top.1.2 hq hq' ht
  rw [eq] at h
  apply h.trans
  convert top.2 (q*t) (mul_nonneg hq ht) using 1
  congr 1
  rw [←eq]; ring

private theorem strict_moment_at_one {r j : ℕ} (hr : 2 ≤ r) (hlo : 2 ≤ j) (hhi : j ≤ r) :
    layerMoment r 1 j < (((r:ℝ)-1)/(2*r-1))^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hi : i < r := by omega
  have hip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hir : (i:ℝ) < r := by exact_mod_cast hi
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  let p := ((r:ℝ)-1)/(2*r-1)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have h := layer_moment_difference hi 1
  rw [layer_sign_at_one_deletion] at h
  have hl : layerMoment r 1 (i+1) < p*layerMoment r 1 i := by
    apply sub_neg.mp
    apply neg_of_mul_neg_right (a:=(r:ℝ)*(2*r-1)*(2*r-1-2*i)) _ (layer_diff_scale_pos hi).le
    rw [show p = ((r:ℝ)-1)/(2*r-1) by rfl,h]
    exact mul_neg_of_pos_of_neg (mul_pos (layerBase_pos hi.le) hip) (sub_neg.mpr hir)
  rw [pow_succ']
  exact hl.trans_le (mul_le_mul_of_nonneg_left (moment_at_one_deletion hr hi.le) hp)

open Filter in
private theorem above_bottom_feasible {r : ℕ} (hr : 2 ≤ r) :
    ∃ m ∈ Set.Ioc ((r:ℝ)-1) (r:ℝ), ∀ t : ℝ, 0 ≤ t →
      generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1)) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have ev : ∀ᶠ m : ℝ in nhds ((r:ℝ)-1), ∀ j ∈ Finset.Icc 2 r,
      layerMoment r ((r:ℝ)-m) j < (m/(2*r-1))^j := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have h := strict_moment_at_one hr (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have cont : Continuous (fun m : ℝ => (m/(2*r-1))^j-layerMoment r ((r:ℝ)-m) j) := by
      unfold layerMoment; fun_prop
    have now : 0 < (((r:ℝ)-1)/(2*r-1))^j-layerMoment r ((r:ℝ)-((r:ℝ)-1)) j := by
      simpa only [sub_sub_cancel] using sub_pos.mpr h
    exact (cont.continuousAt.eventually (lt_mem_nhds now)).mono fun m hm => sub_pos.mp hm
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp ev
  let δ := min (ε/2) (1/2)
  have hp : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let m := (r:ℝ)-1+δ
  have hlt : (r:ℝ)-1 < m := by dsimp [m]; linarith
  have hle : m ≤ r := by dsimp [m]; linarith
  have distm : dist m ((r:ℝ)-1) < ε := by
    rw [Real.dist_eq,show m-((r:ℝ)-1)=δ by dsimp [m]; ring,abs_of_pos hp]
    exact hδ
  have enough (j : ℕ) (hj : j ≤ r) : layerMoment r ((r:ℝ)-m) j ≤ (m/(2*r-1))^j := by
    rcases j with _|(_|j)
    · simp [layerMoment,layerBase]
    · simp [layer_first_moment (r:=r) (show 0<r by omega)]
    · exact (hh distm _ (Finset.mem_Icc.mpr ⟨by omega,hj⟩)).le
  refine ⟨m,⟨hlt,hle⟩,?_⟩
  intro t ht
  rw [generalLayerRay_eq_layerProfile,←div_mul_eq_mul_div]
  have hp' : 0 ≤ m/(2*r-1) := div_nonneg (by linarith) (by linarith)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (n:=r+1) (mul_nonneg hp' ht))
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (enough _ (by simpa using hj)) (pow_nonneg ht j)

/-- The attained threshold lies strictly between the two top integer masses. -/
theorem general_mass_threshold_interior {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Ioo ((r:ℝ)-1) (r:ℝ), ∀ m ∈ Set.Icc ((r:ℝ)-1) (r:ℝ),
      ((∀ t : ℝ, 0 ≤ t → generalLayerRay r m t ≤ Real.exp (m*t/(2*r-1))) ↔ m ≤ θ) := by
  obtain ⟨θ,hθ,hc⟩ := general_mass_threshold hr
  obtain ⟨m,hm,good⟩ := above_bottom_feasible hr
  have low := hm.1.trans_le ((hc m ⟨hm.1.le,hm.2⟩).mp good)
  refine ⟨θ,⟨low,lt_of_le_of_ne hθ.2 ?_⟩,hc⟩
  intro he
  have top := (hc _ hθ).mpr le_rfl
  rw [he] at top
  by_cases major : 3 ≤ r
  · have h := general_pass_lt_quadratic_bound major (m:=(r:ℝ)) (by linarith) le_rfl top
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast major
    have hs : (1:ℝ) < Real.sqrt (((r:ℝ)-1)*(2*r-1)) := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_nonneg ((r:ℝ)-3)])
    have pos := div_pos (sub_pos.mpr hs) (show 0 < 2*(r:ℝ)-3 by linarith)
    linarith
  · obtain rfl : r=2 := by omega
    have h := top (1/2) (by norm_num)
    norm_num [generalLayerRay,blockProfile,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] at h
    have exp := Real.exp_bound' (x:=(1/3:ℝ)) (n:=6) (by norm_num) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at exp
    linarith

end PoissonRoute
