module
public import Poisson.UniformPartition

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private theorem choose_inter_sum {E : Type*} [DecidableEq E] (F S : Finset E) (r : ℕ) :
    ((F ∩ S).card.choose r : ℝ) =
      ∑ T ∈ F.powersetCard r, if T ⊆ S then (1 : ℝ) else 0 := by
  classical
  have he : (F.powersetCard r).filter (· ⊆ S) = (F ∩ S).powersetCard r := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [Finset.sum_boole, he, Finset.card_powersetCard]

/-- A uniform test partition equalizes every binomial hit moment on all fixed
partitions, even in orders above two. -/
theorem uniform_test_binomial_moment_partial {m q : ℕ} (hq : 0 < q)
    (F : Finset (Block m q)) (hF : pairCompatible blockDisjoint F) (r : ℕ) :
    (∑ σ, rowWeight σ * (((F ∩ rowSample σ).card.choose r : ℕ) : ℝ)) =
      (F.card.choose r : ℝ) / ∏ i ∈ Finset.range r, blockProfile q m i := by
  classical
  have hsingle (T : Finset (Block m q)) (hT : T ∈ F.powersetCard r) :
      (∑ σ, rowWeight σ * (if T ⊆ rowSample σ then (1:ℝ) else 0)) =
        1 / ∏ i ∈ Finset.range r, blockProfile q m i := by
    have hsub := (Finset.mem_powersetCard.mp hT).1
    have hc : pairCompatible blockDisjoint T :=
      fun x hx y hy hxy => hF x (hsub hx) y (hsub hy) hxy
    simpa only [mul_ite, mul_one, mul_zero, inclusionMass, ite_eq_left hc,
      (Finset.mem_powersetCard.mp hT).2] using blocks_inclusionMass hq T
  simp_rw [choose_inter_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _T ∈ F.powersetCard r, 1 / ∏ i ∈ Finset.range r, blockProfile q m i :=
      Finset.sum_congr rfl hsingle
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The binomial moment is independent of the fixed perfect test. -/
theorem uniform_test_binomial_moment {m q : ℕ} (hq : 0 < q)
    (F : Finset (Block m q)) (hF : IsUnorderedPartition F) (r : ℕ) :
    (∑ σ, rowWeight σ * (((F ∩ rowSample σ).card.choose r : ℕ) : ℝ)) =
      (m.choose r : ℝ) / ∏ i ∈ Finset.range r, blockProfile q m i := by
  simpa only [unorderedPartition_card hq hF] using uniform_test_binomial_moment_partial hq F hF.1 r

/-- Averaging a fixed-order test over uniform partitions has the same value for
every normalized choice of weights on candidate partitions. -/
theorem mixed_test_binomial_average {m q : ℕ} (hq : 0 < q) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) (r : ℕ) :
    (∑ σ, rowWeight σ * ∑ ω, w ω * (((S ω ∩ rowSample σ).card.choose r : ℕ) : ℝ)) =
      (m.choose r : ℝ) / ∏ i ∈ Finset.range r, blockProfile q m i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ ω, w ω * ∑ σ, rowWeight σ * (((S ω ∩ rowSample σ).card.choose r : ℕ) : ℝ) :=
      Finset.sum_congr rfl (fun ω _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun σ _ => mul_left_comm _ _ _))
    _ = ∑ ω, w ω * ((m.choose r : ℝ) / ∏ i ∈ Finset.range r, blockProfile q m i) := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : w ω = 0
      · simp only [h, zero_mul]
      · rw [uniform_test_binomial_moment hq (S ω) (hS ω h) r]
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

private theorem exists_ge_row_average {m q : ℕ} (v : Equiv.Perm (Fin m × Fin q) → ℝ)
    (c : ℝ) (h : ∑ σ, rowWeight σ * v σ = c) : ∃ σ, c ≤ v σ := by
  classical
  have hn : (∑ σ : Equiv.Perm (Fin m × Fin q), rowWeight σ) = 1 := by
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hp (σ : Equiv.Perm (Fin m × Fin q)) : 0 < rowWeight σ := by
    exact one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  by_contra! hlt
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Equiv.Perm (Fin m × Fin q)))
    (fun σ _ => mul_lt_mul_of_pos_left (hlt σ) (hp σ))
  rw [h, ← Finset.sum_mul, hn, one_mul] at hs
  exact (lt_irrefl c) hs

/-- Sharp worst-test binomial moment: the first assertion lower-bounds every
law's worst test, and the uniform sampling law equalizes all tests. -/
theorem sharp_partition_test_moment {m q : ℕ} (hq : 0 < q) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) (r : ℕ) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (m.choose r : ℝ) / (∏ i ∈ Finset.range r, blockProfile q m i) ≤
        ∑ ω, w ω * (((S ω ∩ F).card.choose r : ℕ) : ℝ)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * (((rowSample σ ∩ F).card.choose r : ℕ) : ℝ)) =
        (m.choose r : ℝ) / (∏ i ∈ Finset.range r, blockProfile q m i)) := by
  constructor
  · obtain ⟨σ,hσ⟩ := exists_ge_row_average _ _ (mixed_test_binomial_average hq S w hS hw r)
    exact ⟨rowSample σ, rowSample_partition σ, hσ⟩
  · intro F hF
    simpa only [Finset.inter_comm] using uniform_test_binomial_moment hq F hF r

private theorem pairing_excess_formula {m : ℕ} (hm : 2 ≤ m) :
    2 * ((m.choose 2 : ℝ) / ∏ i ∈ Finset.range 2, blockProfile 2 m i) -
      ((m : ℝ) / (2*m-1))^2 = (m : ℝ) / ((2*m-1)^2 * (2*m-3)) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0:ℝ) < 2*m-1 := by linarith
  have h3 : (0:ℝ) < 2*m-3 := by linarith
  have h0 : blockProfile 2 m 0 = 2*(m:ℝ)-1 := by
    simp [blockProfile, Nat.cast_sub (by omega : 1 ≤ 2*m)]
  have h₂ : blockProfile 2 m 1 = 2*(m:ℝ)-3 := by
    simp only [blockProfile, Nat.reduceSub, Nat.choose_one_right, mul_one]
    rw [show 2*m-1-2=2*m-3 by omega, Nat.cast_sub (by omega : 3 ≤ 2*m)]
    push_cast
    ring
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, h0, h₂]
  rw [Nat.cast_choose_two]
  field_simp [ne_of_gt h1, ne_of_gt h3]
  ring

/-- On K_(2m), the minimax second factorial excess above the common
uniform-marginal benchmark. The worst test is a deterministic perfect matching.
The lower bound holds even for signed normalized weights; for equal marginals
the benchmark is the square of the test mean. -/
theorem sharp_even_matching_excess {m : ℕ} (hm : 2 ≤ m) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m 2)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) :
    (∃ F : Finset (Block m 2), IsUnorderedPartition F ∧
      (m : ℝ) / ((2*m-1)^2*(2*m-3)) ≤
        2*(∑ ω, w ω * (((S ω ∩ F).card.choose 2 : ℕ) : ℝ)) -
          ((m:ℝ)/(2*m-1))^2) ∧
    (∀ F : Finset (Block m 2), IsUnorderedPartition F →
      2*(∑ σ, rowWeight σ * (((rowSample σ ∩ F).card.choose 2 : ℕ) : ℝ)) -
        ((m:ℝ)/(2*m-1))^2 = (m : ℝ) / ((2*m-1)^2*(2*m-3))) := by
  obtain ⟨⟨F,hF,h⟩,hunif⟩ := sharp_partition_test_moment (m:=m) (by decide : 0 < 2) S w hS hw 2
  constructor
  · exact ⟨F,hF,(pairing_excess_formula hm).symm.le.trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) _)⟩
  · intro F hF
    rw [hunif F hF, pairing_excess_formula hm]

/-- With maximum expected size every positive-weight outcome already covers all
vertices. Positivity of q suffices, including the singleton-block case. -/
theorem full_support_of_maximum_mass {m q : ℕ} (hq : 0 < q) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m q)) (hS : ∀ ω, pairCompatible blockDisjoint (S ω))
    (w : Ω → ℝ) (hpos : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1)
    (hmass : ∑ ω, w ω * ((S ω).card : ℝ) = m) :
    ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω) := by
  classical
  have lecard (ω : Ω) : (S ω).card ≤ m := block_rank_le hq (S ω) (hS ω)
  have hslack : (∑ ω, w ω * (m - ((S ω).card : ℝ))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, hmass, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ =>
    mul_nonneg (hpos ω) (sub_nonneg.mpr (Nat.cast_le.mpr (lecard ω))))).mp hslack
  intro ω hω
  have cardeq : (S ω).card = m := by
    have he := (mul_eq_zero.mp (hz ω (Finset.mem_univ _))).resolve_left hω
    exact Nat.cast_injective (sub_eq_zero.mp he).symm
  refine ⟨hS ω,Finset.eq_univ_of_card _ ?_⟩
  have hd : ((S ω) : Set (Block m q)).PairwiseDisjoint Subtype.val := hS ω
  rw [Finset.card_biUnion hd]
  simp only [fun b : Block m q => b.property, Finset.sum_const, smul_eq_mul,
    cardeq, Fintype.card_prod, Fintype.card_fin]

/-- Every maximal-mass law on partial matchings of K_(2m) has a test with the
displayed factorial gap; a uniform perfect matching attains it simultaneously
for every test. The mass hypothesis alone suffices for this common benchmark. -/
theorem sharp_optimal_even_matching_excess {m : ℕ} (hm : 2 ≤ m) {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m 2)) (hS : ∀ ω, pairCompatible blockDisjoint (S ω))
    (w : Ω → ℝ) (hpos : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1)
    (hmass : ∑ ω, w ω * ((S ω).card : ℝ) = m) :
    (∃ F : Finset (Block m 2), IsUnorderedPartition F ∧
      (m : ℝ) / ((2*m-1)^2*(2*m-3)) ≤
        2*(∑ ω, w ω * (((S ω ∩ F).card.choose 2 : ℕ) : ℝ)) -
          ((m:ℝ)/(2*m-1))^2) ∧
    (∀ F : Finset (Block m 2), IsUnorderedPartition F →
      2*(∑ σ, rowWeight σ * (((rowSample σ ∩ F).card.choose 2 : ℕ) : ℝ)) -
        ((m:ℝ)/(2*m-1))^2 = (m : ℝ) / ((2*m-1)^2*(2*m-3))) :=
  sharp_even_matching_excess hm S w
    (full_support_of_maximum_mass (by decide : 0 < 2) S hS w hpos hw hmass) hw

end PoissonRoute
