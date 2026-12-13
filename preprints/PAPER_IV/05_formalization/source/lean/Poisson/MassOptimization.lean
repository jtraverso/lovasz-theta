module

public import Poisson.SharpObstruction

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

abbrev EightTestPerm := Equiv.Perm (Fin 4 × Fin 2)
abbrev EightBlock := Block 4 2

theorem eight_sum_row_weights : (∑ σ : EightTestPerm, rowWeight σ) = 1 := by
  have h : (Fintype.card EightTestPerm : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, h]

theorem eight_exchange_sums {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (g : EightTestPerm → Ω → ℝ) :
    (∑ σ, rowWeight σ * ∑ i, w i * g σ i) =
      ∑ i, w i * ∑ σ, rowWeight σ * g σ i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

theorem eight_mean_hit_row (S : Finset EightBlock) (hS : pairCompatible blockDisjoint S) :
    (∑ σ : EightTestPerm, rowWeight σ * ((S ∩ rowSample σ).card : ℝ)) = S.card / 7 := by
  simpa [blockProfile] using
    uniform_test_binomial_moment_partial (m := 4) (q := 2) (by decide) S hS 1

theorem eight_uniform_hitting_polynomial (S : Finset EightBlock)
    (hS : pairCompatible blockDisjoint S) (u : ℝ) :
    (∑ σ : EightTestPerm, rowWeight σ * (1+u)^((S ∩ rowSample σ).card)) =
      ∑ r ∈ Finset.range (S.card+1), (S.card.choose r:ℝ) *
        ((1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i)*u^r) := by
  classical
  let α := fun r => 1 / ∏ i ∈ Finset.range r, blockProfile 2 4 i
  have hinc (T : Finset EightBlock) (ht : T ⊆ S) : inclusionMass rowWeight rowSample T = α T.card := by
    have hT : pairCompatible blockDisjoint T := fun x hx y hy hxy => hS x (ht hx) y (ht hy) hxy
    simpa only [ite_eq_left hT, α] using blocks_inclusionMass (by decide : 0 < 2) T
  have ht := transform_constant_on_disjoint rowWeight rowSample S α u hinc
  have heq : transform rowWeight rowSample S (fun _ => u) =
      ∑ σ : EightTestPerm, rowWeight σ * (1+u) ^ ((S ∩ rowSample σ).card) := by
    unfold transform
    refine Finset.sum_congr rfl fun σ _ => congrArg (rowWeight σ * ·) ?_
    calc
      _ = ∏ e ∈ S, if e ∈ rowSample σ then (1+u) else 1 := by
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases h : e ∈ rowSample σ <;> simp [h]
      _ = _ := by rw [← Finset.prod_filter]; simp [Finset.filter_mem_eq_inter]
  exact heq.symm.trans ht

theorem eight_row_lower (S : Finset EightBlock) (hS : pairCompatible blockDisjoint S) :
    (-799 + 575 * (S.card : ℝ)) / 336 ≤
      ∑ σ : EightTestPerm, rowWeight σ * (7/2 : ℝ) ^ ((S ∩ rowSample σ).card) := by
  have ht := eight_uniform_hitting_polynomial S hS (5/2)
  norm_num only [show (1+5/2:ℝ)=7/2 by norm_num] at ht
  rw [ht]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;> norm_num [blockProfile, Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]

theorem eight_card_edges : Fintype.card (Block 4 2) = 28 := by
  norm_num [Block]
  decide

/-- Double counting the hits of a fixed test as a sum of edge weights. -/
theorem eight_hit_sum_by_edges {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (F : Finset (Block 4 2)) :
    (∑ ω, w ω * (((M ω) ∩ F).card : ℝ)) =
      ∑ e ∈ F, ∑ ω, if e ∈ M ω then w ω else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, nsmul_eq_mul, mul_comm]

theorem eight_mean_hit_cap {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset EightBlock)
    (hc : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (F : Finset EightBlock) (hF : IsUnorderedPartition F) :
    (∑ i, w i * (((M i) ∩ F).card : ℝ)) ≤ 4/7 := by
  classical
  rw [eight_hit_sum_by_edges]
  calc
    _ ≤ ∑ _ ∈ F, (1/7 : ℝ) := Finset.sum_le_sum fun e _ => hc e
    _ = _ := by norm_num [unorderedPartition_card (by decide : 0 < 2) hF]

private theorem exponential_chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 4/7) :
    Real.exp (5/2*x) ≤ 1 + (7/4)*(Real.exp (10/7)-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (10/7:ℝ))
    (show 0 ≤ 1-7/4*x by linarith) (show 0 ≤ 7/4*x by positivity)
    (show (1-7/4*x)+(7/4*x)=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show 7/4*x*(10/7) = 5/2*x by ring] at h
  linarith only [h]

theorem eight_exp_upper : Real.exp (10/7) < 10751/2576 := by
  have h := Real.exp_bound' (x := (5/7 : ℝ)) (n := 5) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show (10/7 : ℝ) = 5/7 + 5/7 by ring, Real.exp_add]
  have h2 := mul_self_le_mul_self (Real.exp_pos (5/7)).le h
  linarith only [h2]

/-- An affine upper comparison on every perfect test bounds the total mass. -/
theorem eight_capped_test_affine {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (a B : ℝ) (hlaw : ∀ σ : EightTestPerm,
      (∑ i, w i * (7/2:ℝ)^(((M i) ∩ rowSample σ).card)) ≤
      a + B*(∑ i, w i * (((M i) ∩ rowSample σ).card:ℝ))) :
    (-799+575*(∑ i, w i*((M i).card:ℝ)))/336 ≤
      a + B*((∑ i, w i*((M i).card:ℝ))/7) := by
  classical
  let μ := ∑ i, w i * ((M i).card : ℝ)
  let g := fun (σ : EightTestPerm) (i : Ω) => ((((M i) ∩ rowSample σ).card) : ℝ)
  have hav : (∑ σ, rowWeight σ * ∑ i, w i * g σ i) = μ/7 := by
    rw [eight_exchange_sums]
    simp only [g, eight_mean_hit_row _ (hM _), μ, ← mul_div_assoc, Finset.sum_div]
  have hlower := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (eight_row_lower (M i) (hM i)) (hw i)
  have hupper := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (hlaw σ) (show 0 ≤ rowWeight σ by unfold rowWeight; positivity)
  have hswap := eight_exchange_sums w (fun (σ : EightTestPerm) (i : Ω) => (7/2 : ℝ)^(((M i) ∩ rowSample σ).card))
  rw [← hswap] at hlower
  have hh := hlower.trans hupper
  have hl : (∑ i, w i * ((-799+575*((M i).card:ℝ))/336)) = (-799+575*μ)/336 := by
    dsimp [μ]
    simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    simp_rw [show ∀ i, w i*(575*((M i).card:ℝ))=575*(w i*((M i).card:ℝ)) by intro i; ring]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hn]
    ring
  have hu : (∑ σ : EightTestPerm, rowWeight σ * (a+B*∑ i, w i*g σ i)) = a+B*(μ/7) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, eight_sum_row_weights, one_mul]
    simp_rw [show ∀ σ : EightTestPerm, rowWeight σ*(B*∑ i, w i*g σ i) =
      B*(rowWeight σ*∑ i, w i*g σ i) by intro σ; ring]
    rw [← Finset.mul_sum, hav]
  rw [hl, hu] at hh
  exact hh

/-- A positive Poisson test at the single activity 5/2 already forces a
strict loss of mass for any capped law on partial matchings of eight labels. -/
theorem eight_capped_poisson_mass_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (hcap : ∀ e, (∑ i, if e ∈ M i then w i else 0) ≤ 1/7)
    (htest : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (7/2:ℝ)^(((M i) ∩ F).card)) ≤
        Real.exp ((5/2) * ∑ i, w i * (((M i) ∩ F).card:ℝ))) :
    (∑ i, w i * ((M i).card : ℝ)) ≤ 1135/(659-84*Real.exp (10/7)) ∧
      1135/(659-84*Real.exp (10/7)) < 92/25 := by
  classical
  let μ := ∑ i, w i * ((M i).card : ℝ)
  let B := (7/4)*(Real.exp (10/7)-1)
  let g := fun (σ : EightTestPerm) (i : Ω) => ((((M i) ∩ rowSample σ).card) : ℝ)
  have hup (σ : EightTestPerm) : (∑ i, w i * (7/2 : ℝ)^(((M i) ∩ rowSample σ).card)) ≤
      1 + B*(∑ i, w i*g σ i) := by
    have hp := rowSample_partition σ
    apply (htest _ hp).trans
    exact exponential_chord (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
      (eight_mean_hit_cap w M hcap _ hp)
  have hh := eight_capped_test_affine w M hw hn hM 1 B hup
  dsimp [B] at hh
  have he := eight_exp_upper
  have hd : 0 < 659-84*Real.exp (10/7) := by linarith only [he]
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith only [hh]),
    (div_lt_iff₀ hd).mpr (by linarith only [he])⟩

end PoissonRoute
