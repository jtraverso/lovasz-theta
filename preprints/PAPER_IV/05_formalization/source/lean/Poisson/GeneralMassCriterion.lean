module
public import Poisson.GeneralMassRay
public import Poisson.LawCriterion
import all Poisson.PerfectMeans
import all Poisson.Equipartition

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

private theorem choose_below_endpoint (k s R j : ℕ) (hk : k ≤ s) (hs : s ≤ R+1) :
    s.choose (j+1) ≤ k.choose (j+1) + (s-k)*R.choose j := by
  induction s, hk using Nat.le_induction with
  | base => simp
  | succ s hks ih =>
    have h := ih (by omega)
    have inc := Nat.choose_le_choose j (by omega : s ≤ R)
    rw [Nat.choose_succ_succ,show s+1-k = (s-k)+1 by omega, Nat.add_mul,one_mul]
    simp only [Nat.succ_eq_add_one]
    omega

/-- The chord joining the last two binomial coefficients is a lower supporting
line at every integer cardinality. The case of zero marked edges is included. -/
theorem general_binomial_support {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (j : ℕ) :
    (r.choose j : ℝ)*(1-(j:ℝ)*((r:ℝ)-k)/r) ≤ (k.choose j : ℝ) := by
  cases r with
  | zero => omega
  | succ R =>
    cases j with
    | zero => simp
    | succ j =>
      have diff := choose_below_endpoint k (R+1) R j hk le_rfl
      have hr' : (0:ℝ) < (R:ℝ)+1 := by positivity
      have hd : ((R+1).choose (j+1):ℝ) ≤ k.choose (j+1)+(((R:ℝ)+1)-k)*(R.choose j:ℝ) := by
        exact_mod_cast (show (R+1).choose (j+1) ≤ k.choose (j+1) + ((R+1)-k)*R.choose j from diff)
      have mulid : ((R:ℝ)+1)*(R.choose j:ℝ) = ((R+1).choose (j+1):ℝ)*((j:ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq R j
      push_cast
      rw [show 1-((j:ℝ)+1)*((R:ℝ)+1-k)/(R+1) =
        ((R+1)-(j+1)*(R+1-k))/(R+1) by field_simp, ←mul_div_assoc, div_le_iff₀ hr']
      linear_combination ((R:ℝ)+1)*hd + ((R:ℝ)+1-k)*mulid

private theorem general_hit_row {r : ℕ} (hr : 0 < r) (S : Finset (Block r 2))
    (hS : pairCompatible blockDisjoint S) (u : ℝ) (hu : 0 ≤ u) :
    generalLayerRay r S.card u ≤
      ∑ σ, rowWeight σ * (1+u)^((S ∩ rowSample σ).card) := by
  rw [uniform_partial_hit_polynomial (by decide : 0 < 2) S hS (1+u)]
  simp only [add_sub_cancel_left]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  let f := fun j : ℕ => u^j*((S.card.choose j : ℝ)/∏ i ∈ Finset.range j, blockProfile 2 r i)
  have ext : (∑ j ∈ Finset.range (S.card+1), f j) = ∑ j ∈ Finset.range (r+1), f j := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [f,Nat.choose_eq_zero_of_lt (show S.card < j by omega)]
  change generalLayerRay r S.card u ≤ ∑ j ∈ Finset.range (S.card+1), f j
  rw [ext]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu j)
  apply div_le_div_of_nonneg_right (general_binomial_support hr hs j)
  exact Finset.prod_nonneg fun a _ => by unfold blockProfile; positivity

private theorem general_ray_affine (r : ℕ) (u m : ℝ) :
    generalLayerRay r m u = generalLayerRay r 0 u + m*(generalLayerRay r 1 u-generalLayerRay r 0 u) := by
  unfold generalLayerRay
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem general_exchange_sums {r : ℕ} {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (g : Equiv.Perm (Fin r × Fin 2) → Ω → ℝ) :
    (∑ σ, rowWeight σ * ∑ i, w i * g σ i) =
      ∑ i, w i * ∑ σ, rowWeight σ * g σ i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

private theorem general_mean_hit_row {r : ℕ} (hr : 2 ≤ r) (S : Finset (Block r 2)) (hS : pairCompatible blockDisjoint S) :
    (∑ σ : Equiv.Perm (Fin r × Fin 2), rowWeight σ * ((S ∩ rowSample σ).card : ℝ)) = S.card / (2*(r:ℝ)-1) := by
  simpa [profile_pair_zero hr] using
    uniform_test_binomial_moment_partial (m := r) (q := 2) (by decide) S hS 1

private theorem general_hit_sum_by_edges {r : ℕ} {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (F : Finset (Block r 2)) :
    (∑ ω, w ω * (((M ω) ∩ F).card : ℝ)) =
      ∑ e ∈ F, ∑ ω, if e ∈ M ω then w ω else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, nsmul_eq_mul, mul_comm]

/-- Every law on partial matchings has at least this average transform over
uniform perfect tests. For the top two sizes the interpolation is exact. -/
theorem general_layer_ray_lower {r : ℕ} (hr : 2 ≤ r) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u) :
    generalLayerRay r (∑ i, w i * ((M i).card : ℝ)) u ≤
      ∑ σ : Equiv.Perm (Fin r × Fin 2), rowWeight σ * ∑ i, w i * (1+u)^((M i ∩ rowSample σ).card) := by
  rw [general_exchange_sums]
  let A := generalLayerRay r 0 u
  let B := generalLayerRay r 1 u - A
  have ha (z : ℝ) : generalLayerRay r z u = A + z*B := general_ray_affine r u z
  calc
    _ = ∑ i, w i*generalLayerRay r ((M i).card:ℝ) u := by
      simp_rw [ha, mul_add]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul, ← mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (general_hit_row (by omega) _ (hM i) u hu) (hw i)

private theorem general_layer_ray_forced {r : ℕ} (hr : 2 ≤ r) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i=1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ F, IsUnorderedPartition F → (∑ i, w i * (1+u)^((M i ∩ F).card)) ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/(2*(r:ℝ)-1))) :
    generalLayerRay r (∑ i, w i*((M i).card:ℝ)) u ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/(2*(r:ℝ)-1)) := by
  have hl := general_layer_ray_lower hr w M hw hn hM u hu
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun (σ : Equiv.Perm (Fin r × Fin 2)) _ =>
    mul_le_mul_of_nonneg_left (h _ (rowSample_partition σ))
      (show 0 ≤ rowWeight σ by unfold rowWeight; positivity)
  rw [← Finset.sum_mul,row_weight_normalized r 2,one_mul] at hh
  exact hl.trans hh

private theorem general_indicator_perfect_test {r : ℕ} {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (F : Finset (Block r 2)) (t : ℝ) :
    transform w M Finset.univ (fun e => if e ∈ F then t else 0) =
      ∑ ω, w ω*(1+t)^((M ω ∩ F).card) := by
  classical
  unfold transform
  refine Finset.sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
  calc
    _ = ∏ e : Block r 2, if e ∈ M ω ∩ F then (1+t) else 1 := by
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hm : e ∈ M ω <;> by_cases hf : e ∈ F <;> simp [hm,hf]
    _ = _ := by
      rw [←Finset.prod_filter]
      have hf : (Finset.univ.filter (fun e => e ∈ M ω ∩ F)) = M ω ∩ F := by ext; simp
      rw [hf,Finset.prod_const]

/-- The common mean of all perfect tests is determined by the total expected size. -/
theorem general_common_test_mean {r : ℕ} (hr : 2 ≤ r) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    {c : ℝ} (hc : ∀ F, IsUnorderedPartition F →
      (∑ e ∈ F, inclusionMass w M {e}) = c) :
    c = (∑ i, w i * ((M i).card : ℝ))/(2*(r:ℝ)-1) := by
  classical
  have h (F : Finset (Block r 2)) (hF : IsUnorderedPartition F) :
      (∑ i, w i * (((M i) ∩ F).card : ℝ)) = c := by
    rw [general_hit_sum_by_edges]
    simpa [inclusionMass] using hc F hF
  calc
    c = ∑ σ : Equiv.Perm (Fin r × Fin 2), rowWeight σ *
          ∑ i, w i * ((M i ∩ rowSample σ).card : ℝ) := by
      simp_rw [h _ (rowSample_partition _), ← Finset.sum_mul, row_weight_normalized r 2, one_mul]
    _ = _ := by
      rw [general_exchange_sums]
      simp_rw [general_mean_hit_row hr _ (hM _), mul_div_assoc', ← Finset.sum_div]

/-- Every admissible finite matching law with common perfect-test means obeys
the scalar ray bound at its own expected mass. -/
theorem general_common_mean_ray {r : ℕ} (hr : 2 ≤ r) {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hc : ∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c)
    (hP : ∀ a : Block r 2 → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)) :
    ∀ u : ℝ, 0 ≤ u → generalLayerRay r (∑ i, w i * ((M i).card : ℝ)) u ≤
      Real.exp ((∑ i, w i * ((M i).card : ℝ))*u/(2*(r:ℝ)-1)) := by
  classical
  obtain ⟨c,hc⟩ := hc
  have hmean := general_common_test_mean hr w M hM hc
  intro u hu
  apply general_layer_ray_forced hr w M hw hn hM u hu
  intro F hF
  let p := fun e : Block r 2 => inclusionMass w M {e}
  have hc' : (∑ e ∈ F, p e) = c := hc F hF
  have h := hP (fun e => if e ∈ F then u else 0)
    (fun e => by split <;> first | exact hu | exact le_rfl)
  rw [general_indicator_perfect_test] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  change (∑ e, p e * (if e ∈ F then u else 0)) = _
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.sum_mul, hc', hmean]
  ring


end PoissonRoute
