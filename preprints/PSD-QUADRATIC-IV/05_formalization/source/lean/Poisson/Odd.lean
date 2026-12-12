module
public import Poisson.Rank
public import Poisson.Transport

@[expose] public section

namespace PoissonRoute
open scoped BigOperators
open PoissonMatching

/-- Delete the dummy edge and restrict the sample to the observed real edges. -/
noncomputable def oddObserved {m : ℕ} (H : Finset (Block m 2))
    (σ : Equiv.Perm (Fin m × Fin 2)) : Finset (Block m 2) :=
  H ∩ rowSample σ

/-- Boundary case: deleting one of two vertices leaves no observable pair. -/
theorem one_vertex_dummy (dummy : Fin 1 × Fin 2) (H : Finset (Block 1 2))
    (havoid : ∀ e ∈ H, dummy ∉ e.val) : H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hfull : e.val = Finset.univ := Finset.eq_univ_of_card _ (by simpa using e.property)
  apply havoid e he
  rw [hfull]
  exact Finset.mem_univ dummy

/-- Matchings on 2m vertices that avoid a distinguished vertex use at most m-1 pairs. -/
theorem avoiding_dummy_rank {m : ℕ} (dummy : Fin m × Fin 2)
    (K : Finset (Block m 2)) (hK : pairCompatible blockDisjoint K)
    (havoid : ∀ e ∈ K, dummy ∉ e.val) : K.card < m := by
  classical
  have hd : (K : Set (Block m 2)).PairwiseDisjoint (fun e => e.val) := by
    intro x hx y hy hxy
    exact hK x hx y hy hxy
  have hsize : (K.biUnion fun e => e.val).card = K.card * 2 := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _e ∈ K, 2 :=
        Finset.sum_congr rfl fun e _ => e.property
      _ = _ := by simp
  have hsub : (K.biUnion fun e => e.val) ⊆ Finset.univ.erase dummy := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => havoid e he (h ▸ hve), Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [hsize, Finset.card_erase_of_mem (Finset.mem_univ dummy), Finset.card_univ] at hc
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hm := dummy.1.isLt
  omega

private theorem pair_profile_zero {m : ℕ} (hm : 2 ≤ m) :
    blockProfile 2 m 0 = 2*(m:ℝ)-1 := by
  have hpos : 1 ≤ 2*m := by omega
  unfold blockProfile
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.reduceSub, Nat.choose_one_right]
  rw [Nat.cast_sub hpos]
  push_cast
  ring

theorem odd_observed_poisson {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2)
    (H : Finset (Block m 2)) (havoid : ∀ e ∈ H, dummy ∉ e.val) :
    PoissonOn rowWeight rowSample H (1 / blockProfile 2 m 0) := by
  apply (perfect_pairing_poisson_iff_no_marked_perfect hm H).mpr
  rintro ⟨K, hKH, hK, he⟩
  exact (avoiding_dummy_rank dummy K hK (fun e h => havoid e (hKH h))).ne he


private theorem observed_transform {m : ℕ} (H : Finset (Block m 2)) (a : Block m 2 → ℝ) :
    transform rowWeight rowSample H a =
      ∑ σ, rowWeight σ * ∏ e ∈ oddObserved H σ, (1+a e) := by
  classical
  unfold transform
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  calc
    _ = ∏ e ∈ H, (if e ∈ rowSample σ then 1+a e else 1) := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases h : e ∈ rowSample σ <;> simp [h]
    _ = _ := by rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]; rfl

/-- The explicit subset sampler for a dummy-deleted uniform perfect matching
    obeys the Poisson transform for any prescribed marginal vector z in the cube. -/
theorem odd_matching_thinning {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2)
    (H : Finset (Block m 2)) (havoid : ∀ e ∈ H, dummy ∉ e.val)
    (z a : Block m 2 → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hzcap : ∀ e ∈ H, z e ≤ 1 / blockProfile 2 m 0) (ha : ∀ e, 0 ≤ a e) :
    let q := fun e => if e ∈ H then z e / (1 / blockProfile 2 m 0) else 0
    (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧
     (∑ σ, rowWeight σ * ∑ T ∈ (oddObserved H σ).powerset,
        retentionWeight q (oddObserved H σ) T * ∏ e ∈ T, (1+a e)) ≤
       Real.exp (∑ e ∈ H, z e * a e) := by
  classical
  let p : ℝ := 1 / blockProfile 2 m 0
  let q : Block m 2 → ℝ := fun e => if e ∈ H then z e / p else 0
  have hp : 0 < p := by
    dsimp [p]
    rw [pair_profile_zero hm]
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_pos.mpr (by linarith)
  have hq (e) : 0 ≤ q e ∧ q e ≤ 1 := by
    by_cases he : e ∈ H
    · have h := retention_probability p (z e) hp (hz e) (hzcap e he)
      simpa [q, he] using And.intro h.1 h.2.1
    · simp [q, he]
  have hqz (e) (he : e ∈ H) : p*q e = z e := by
    simpa [q, he] using (retention_probability p (z e) hp (hz e) (hzcap e he)).2.2
  change (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧ _
  refine ⟨hq, ?_⟩
  change (∑ σ, rowWeight σ * ∑ T ∈ (oddObserved H σ).powerset,
       retentionWeight q (oddObserved H σ) T * ∏ e ∈ T, (1+a e)) ≤ _
  simp_rw [retention_transform]
  have h := odd_observed_poisson hm dummy H havoid (fun e => q e * a e)
    (fun e => mul_nonneg (hq e).1 (ha e))
  rw [observed_transform] at h
  change _ ≤ Real.exp (p * ∑ e ∈ H, q e * a e) at h
  have heq : p * ∑ e ∈ H, q e * a e = ∑ e ∈ H, z e*a e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [← mul_assoc,hqz e he]
  simpa only [heq] using h

/-- The base row law has the exact marginal on each observed real edge. -/
theorem odd_gross_marginal {m : ℕ} (H : Finset (Block m 2)) (e : Block m 2) (he : e ∈ H) :
    (∑ σ, rowWeight σ * (if e ∈ oddObserved H σ then (1 : ℝ) else 0)) =
    1 / blockProfile 2 m 0 := by
  classical
  have hcompat : pairCompatible blockDisjoint ({e} : Finset (Block m 2)) := by
    intro a ha b hb h
    simp only [Finset.mem_singleton] at ha hb
    exact False.elim (h (ha.trans hb.symm))
  have h := blocks_inclusionMass (m := m) (q := 2) (by decide) {e}
  rw [ite_eq_left hcompat] at h
  simp only [Finset.card_singleton, Finset.prod_range_one] at h
  calc
    _ = inclusionMass rowWeight rowSample {e} := by
      unfold inclusionMass
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hm : e ∈ rowSample σ <;> simp [oddObserved, he, hm]
    _ = _ := h

/-- Requested marginals after thinning. A value outside the observed family
    is taken to be zero. -/
theorem odd_exact_marginals {m : ℕ} (hm : 2 ≤ m)
    (H : Finset (Block m 2)) (z : Block m 2 → ℝ) (e : Block m 2) :
    let p := 1 / blockProfile 2 m 0
    let q := fun e => if e ∈ H then z e / p else 0
    (∑ σ, rowWeight σ * ∑ T ∈ (oddObserved H σ).powerset,
      retentionWeight q (oddObserved H σ) T * (if e ∈ T then (1 : ℝ) else 0)) =
      if e ∈ H then z e else 0 := by
  classical
  dsimp only
  rw [thinned_marginal]
  by_cases he : e ∈ H
  · rw [ite_eq_left he, ite_eq_left he, odd_gross_marginal H e he]
    have hp : 0 < blockProfile 2 m 0 := by
      rw [pair_profile_zero hm]
      have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    field_simp [ne_of_gt hp]
  · simp [he]

/-- The objective in the box is exactly the sum of the prescribed caps on H. -/
theorem odd_attained_mass {m : ℕ} (hm : 2 ≤ m)
    (H : Finset (Block m 2)) (z : Block m 2 → ℝ) :
    let p := 1 / blockProfile 2 m 0
    let q := fun e => if e ∈ H then z e / p else 0
    (∑ σ, rowWeight σ * ∑ T ∈ (oddObserved H σ).powerset,
      retentionWeight q (oddObserved H σ) T * (T.card : ℝ)) = ∑ e ∈ H, z e := by
  classical
  dsimp only
  rw [thinned_expected_card]
  calc
    _ = ∑ e, (if e ∈ H then z e else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      have h := odd_exact_marginals hm H z e
      dsimp only at h
      rw [thinned_marginal] at h
      exact h
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Joint finite law: nonnegative, normalized, exact caps, optimal mass and
    a Poisson upper transform simultaneously for all activities. -/
theorem odd_exact_rounding {m : ℕ} (hm : 2 ≤ m) (dummy : Fin m × Fin 2)
    (H : Finset (Block m 2)) (havoid : ∀ e ∈ H, dummy ∉ e.val)
    (z : Block m 2 → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hzcap : ∀ e ∈ H, z e ≤ 1 / blockProfile 2 m 0) :
    let p := 1 / blockProfile 2 m 0
    let q := fun e => if e ∈ H then z e / p else 0
    let S := oddObserved H
    (∀ σ T, 0 ≤ rowWeight σ * retentionWeight q (S σ) T) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset, retentionWeight q (S σ) T) = 1 ∧
    (∀ e, (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (if e ∈ T then (1 : ℝ) else 0)) =
        if e ∈ H then z e else 0) ∧
    (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
      retentionWeight q (S σ) T * (T.card : ℝ)) = ∑ e ∈ H, z e ∧
    (∀ a : Block m 2 → ℝ, (∀ e, 0 ≤ a e) →
      (∑ σ, rowWeight σ * ∑ T ∈ (S σ).powerset,
         retentionWeight q (S σ) T * ∏ e ∈ T, (1+a e)) ≤
        Real.exp (∑ e ∈ H, z e*a e)) := by
  classical
  dsimp only
  have hq := (odd_matching_thinning hm dummy H havoid z (fun _ => 0)
    hz hzcap (fun _ => le_rfl)).1
  refine ⟨?_, ?_, odd_exact_marginals hm H z, odd_attained_mass hm H z, ?_⟩
  · intro σ T
    exact mul_nonneg (by unfold rowWeight; positivity)
      (retentionWeight_nonneg _ (fun e => (hq e).1) (fun e => (hq e).2) _ _)
  · apply thinned_normalized
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, Fintype.card_ne_zero]
  · intro a ha
    exact (odd_matching_thinning hm dummy H havoid z a hz hzcap ha).2

end PoissonRoute
