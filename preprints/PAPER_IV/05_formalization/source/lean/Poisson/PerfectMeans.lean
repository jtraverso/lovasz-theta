module
public import Poisson.SharpObstruction

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private abbrev PairPerm (m : ℕ) := Equiv.Perm (Fin m × Fin 2)

private noncomputable def pairHit {m : ℕ} (σ : PairPerm m) (e : Block m 2) : ℝ :=
  if e ∈ rowSample σ then 1 else 0

private theorem profile_pair_zero {m : ℕ} (hm : 2 ≤ m) :
    blockProfile 2 m 0 = 2*(m:ℝ)-1 := by
  simp [blockProfile, Nat.cast_sub (by omega : 1 ≤ 2*m)]

private theorem profile_pair_one {m : ℕ} (hm : 2 ≤ m) :
    blockProfile 2 m 1 = 2*(m:ℝ)-3 := by
  simp only [blockProfile, Nat.reduceSub, Nat.choose_one_right, mul_one]
  rw [show 2*m-1-2=2*m-3 by omega, Nat.cast_sub (by omega : 3 ≤ 2*m)]
  push_cast
  ring

private theorem single_pair_mass {m : ℕ} (hm : 2 ≤ m) (e : Block m 2) :
    inclusionMass rowWeight rowSample {e} = 1/(2*(m:ℝ)-1) := by
  classical
  have hc : pairCompatible blockDisjoint {e} := by simp [pairCompatible]
  simp [blocks_inclusionMass (by decide : 0<2), hc, profile_pair_zero hm]

private theorem pair_mass_of_hit {m : ℕ} (e f : Block m 2) :
    (∑ σ, rowWeight σ * (pairHit σ e * pairHit σ f)) =
      inclusionMass rowWeight rowSample {e,f} := by
  unfold inclusionMass pairHit
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : e ∈ rowSample σ <;> by_cases g : f ∈ rowSample σ <;>
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, h, g]

private theorem kernel_pair_overlap {m : ℕ} (hm : 2 ≤ m) (e f : Block m 2) :
    ((2*(m:ℝ)-1)*(2*m-3)) * inclusionMass rowWeight rowSample {e,f} =
      1 - ((e.val ∩ f.val).card : ℝ) + (if e=f then 2*(m:ℝ)-2 else 0) := by
  classical
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 2*(m:ℝ)-1 ≠ 0 := by linarith
  have h₃ : 2*(m:ℝ)-3 ≠ 0 := by linarith
  by_cases h : e=f
  · subst f
    simp [single_pair_mass hm, e.property]
    field_simp
    ring
  have hc : pairCompatible blockDisjoint {e,f} ↔ Disjoint e.val f.val := by
    constructor
    · intro H
      exact H e (by simp) f (by simp) h
    · intro HD a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact HD
      · exact HD.symm
      · exact (hab rfl).elim
  rw [blocks_inclusionMass (by decide : 0<2)]
  by_cases hd : Disjoint e.val f.val
  · simp [hc.mpr hd, Finset.disjoint_iff_inter_eq_empty.mp hd, h, Finset.prod_range_succ,
      profile_pair_zero hm, profile_pair_one hm]
    field_simp
  · have hcard : (e.val ∩ f.val).card = 1 := by
      have hne : (e.val ∩ f.val).card ≠ 0 := fun hh =>
        hd (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hh))
      have he := Finset.card_le_card (Finset.inter_subset_left (s₁ := e.val) (s₂ := f.val))
      rw [e.property] at he
      have hneq : (e.val ∩ f.val).card ≠ 2 := by
        intro hh
        have ha := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := e.val) (s₂ := f.val))
          (show e.val.card ≤ (e.val ∩ f.val).card by rw [e.property,hh])
        have hb := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := e.val) (s₂ := f.val))
          (show f.val.card ≤ (e.val ∩ f.val).card by rw [f.property,hh])
        exact h (Subtype.ext (ha.symm.trans hb))
      omega
    have hnc : ¬pairCompatible blockDisjoint {e,f} := fun hp => hd (hc.mp hp)
    simp [hnc, hcard, h]

private theorem overlap_as_degree {m : ℕ} (p : Block m 2 → ℝ) (e : Block m 2) :
    (∑ f, ((e.val ∩ f.val).card : ℝ) * p f) =
      ∑ v ∈ e.val, ∑ f, if v ∈ f.val then p f else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter,nsmul_eq_mul]


private theorem single_pair_hit {m : ℕ} (hm : 2 ≤ m) (e : Block m 2) :
    (∑ σ, rowWeight σ * pairHit σ e) = 1/(2*(m:ℝ)-1) := by
  convert single_pair_mass hm e using 1
  unfold inclusionMass pairHit
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : e ∈ rowSample σ <;> simp [h]

/-- Double counting the score of perfect matchings containing a specified edge. -/
private theorem incidence_score_identity {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ)
    (e : Block m 2) :
    ((2*(m:ℝ)-1)*(2*m-3)) * (∑ σ, (rowWeight σ * pairHit σ e) * ∑ f ∈ rowSample σ, p f) =
      (∑ f,p f) - (∑ v ∈ e.val, ∑ f, if v ∈ f.val then p f else 0) + (2*m-2)*p e := by
  classical
  have score (σ : PairPerm m) : (∑ f, pairHit σ f * p f) = ∑ f ∈ rowSample σ, p f := by
    simp [pairHit,ite_mul]
  have hsum : (∑ f, inclusionMass rowWeight rowSample {e,f} * p f) =
      ∑ σ, (rowWeight σ * pairHit σ e) * ∑ f ∈ rowSample σ, p f := by
    simp_rw [← pair_mass_of_hit, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← score, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [← hsum, Finset.mul_sum]
  have eq (f : Block m 2) :
      ((2*(m:ℝ)-1)*(2*m-3))*(inclusionMass rowWeight rowSample {e,f} * p f) =
        p f - ((e.val ∩ f.val).card : ℝ)*p f + (if e=f then (2*(m:ℝ)-2)*p e else 0) := by
    rw [← mul_assoc, kernel_pair_overlap hm]
    split_ifs with h <;> subst_vars <;> ring
  simp_rw [eq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, overlap_as_degree]

/-- Edgewise identity for a constant-weight perfect matching. It gives the
endpoint potentials directly from the incident weight sums. -/
theorem perfect_weight_degree_identity {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ)
    (c : ℝ) (hc : ∀ F : Finset (Block m 2), IsUnorderedPartition F → (∑ f ∈ F, p f) = c)
    (e : Block m 2) :
    (2*(m:ℝ)-2)*p e = (∑ v ∈ e.val, ∑ f, if v ∈ f.val then p f else 0) +
      (2*m-3)*c - ∑ f, p f := by
  have h := incidence_score_identity hm p e
  simp_rw [hc _ (rowSample_partition _), ← Finset.sum_mul, single_pair_hit hm] at h
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 2*(m:ℝ)-1 ≠ 0 := by linarith
  rw [show ((2*(m:ℝ)-1)*(2*m-3))*(1/(2*m-1)*c) = (2*m-3)*c by field_simp] at h
  linarith

/-- Approximate equality of all perfect test scores controls distance to the
vertex-potential subspace in the coordinate supremum norm. The potential is
explicit in terms of weighted degrees and the chosen center c. -/
theorem perfect_weight_stability {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ)
    (c ε : ℝ)
    (hc : ∀ F : Finset (Block m 2), IsUnorderedPartition F → |(∑ f ∈ F, p f)-c| ≤ ε) :
    ∃ b : (Fin m × Fin 2) → ℝ, ∀ e : Block m 2,
      |p e - ∑ v ∈ e.val, b v| ≤ ((2*(m:ℝ)-3)/(2*m-2))*ε := by
  classical
  let A : ℝ := 2*(m:ℝ)-1
  let B : ℝ := 2*(m:ℝ)-3
  let C : ℝ := 2*(m:ℝ)-2
  let D (v : Fin m × Fin 2) := ∑ f : Block m 2, if v ∈ f.val then p f else 0
  let L : ℝ := B*c-∑ f,p f
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨fun v => (D v+L/2)/C,?_⟩
  intro e
  let w := fun σ : PairPerm m => rowWeight σ * pairHit σ e
  let s := fun σ : PairPerm m => ∑ f ∈ rowSample σ, p f
  have hw (σ : PairPerm m) : 0 ≤ w σ := by
    dsimp [w,pairHit,rowWeight]; split_ifs <;> positivity
  have hn : (∑ σ,w σ) = 1/A := single_pair_hit hm e
  have hmean : |(∑ σ,w σ*s σ) - c/A| ≤ ε/A := by
    have HE : (∑ σ, w σ * (s σ-c)) = (∑ σ,w σ*s σ) - c/A := by
      simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul,hn]
      ring
    rw [← HE]
    calc
      _ ≤ ∑ σ, |w σ*(s σ-c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, w σ*ε := Finset.sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_nonneg (hw σ)]
        exact mul_le_mul_of_nonneg_left (hc _ (rowSample_partition σ)) (hw σ)
      _ = _ := by rw [← Finset.sum_mul, hn]; ring
  have incidence := incidence_score_identity hm p e
  change A*B*(∑ σ,w σ*s σ) = (∑ f,p f) - (∑ v ∈ e.val, D v) + C*p e at incidence
  have hedge : C*(p e - ∑ v ∈ e.val, (D v + L/2)/C) =
      A*B*((∑ σ,w σ*s σ)-c/A) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const,e.property,two_nsmul]
    rw [mul_sub,mul_sub,incidence]
    dsimp only [L]
    field_simp [ne_of_gt hA,ne_of_gt hC]
    ring
  change |p e - ∑ v ∈ e.val, (D v + L/2)/C| ≤ (B/C)*ε
  apply le_of_mul_le_mul_left _ hC
  calc
    _ = |A*B*((∑ σ,w σ*s σ)-c/A)| := by rw [← hedge,abs_mul,abs_of_pos hC]
    _ = A*B*|(∑ σ,w σ*s σ)-c/A| := by rw [abs_mul,abs_of_pos (mul_pos hA hB)]
    _ ≤ A*B*(ε/A) := mul_le_mul_of_nonneg_left hmean (mul_pos hA hB).le
    _ = _ := by field_simp [ne_of_gt hA,ne_of_gt hC]

/-- Constant perfect matching weights on the even complete graph are precisely
the sums of vertex potentials on edges. Potentials may have either sign. -/
theorem perfect_weight_constant_iff_vertex_potentials {m : ℕ} (hm : 2 ≤ m)
    (p : Block m 2 → ℝ) :
    (∃ c : ℝ, ∀ F : Finset (Block m 2), IsUnorderedPartition F → (∑ e ∈ F, p e) = c) ↔
    ∃ b : (Fin m × Fin 2) → ℝ, ∀ e : Block m 2, p e = ∑ v ∈ e.val, b v := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨b,hb⟩ := perfect_weight_stability hm p c 0
      (fun F hF => by rw [hc F hF]; simp)
    refine ⟨b,fun e => ?_⟩
    have h := hb e
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at h
    exact h
  · rintro ⟨b,hb⟩
    refine ⟨∑ v,b v, fun F hF => ?_⟩
    have hd : (F : Set (Block m 2)).PairwiseDisjoint Subtype.val := hF.1
    simp_rw [hb]
    rw [← Finset.sum_biUnion hd, hF.2]


/-- Exact uncentered second moment of the total weight on a uniform perfect
matching. Incident pairs are accounted for by the squared weighted degrees. -/
theorem perfect_weight_second_moment {m : ℕ} (hm : 2 ≤ m) (p : Block m 2 → ℝ) :
    ((2*(m:ℝ)-1)*(2*m-3)) * (∑ σ, rowWeight σ * (∑ e ∈ rowSample σ,p e)^2) =
      (2*m-2)*(∑ e,p e ^ 2) + (∑ e,p e)^2 -
        ∑ v, (∑ e : Block m 2, if v ∈ e.val then p e else 0)^2 := by
  classical
  let s (σ : PairPerm m) := ∑ f ∈ rowSample σ,p f
  let D (v : Fin m × Fin 2) := ∑ f : Block m 2, if v ∈ f.val then p f else 0
  let W := ∑ e,p e
  let C : ℝ := 2*(m:ℝ)-2
  let K : ℝ := (2*(m:ℝ)-1)*(2*m-3)
  have score (σ : PairPerm m) : (∑ f, pairHit σ f * p f) = s σ := by
    simp [s,pairHit,ite_mul]
  have diag : (∑ e, p e * ∑ σ, (rowWeight σ * pairHit σ e) * s σ) =
      ∑ σ, rowWeight σ * (s σ)^2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc
      _ = (∑ e, pairHit σ e*p e)*(rowWeight σ*s σ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
      _ = _ := by rw [score]; ring
  have lift (e : Block m 2) :
      p e * (∑ v ∈ e.val, D v) = ∑ v, (if v ∈ e.val then p e else 0) * D v := by
    rw [Finset.mul_sum]
    simp [ite_mul]
  have d2 : (∑ e, p e * (∑ v ∈ e.val, D v)) = ∑ v, (D v)^2 := by
    simp_rw [lift]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul,pow_two]
  have localEq (e : Block m 2) : K * (p e * ∑ σ, (rowWeight σ * pairHit σ e) * s σ) =
      p e*W - p e*(∑ v ∈ e.val,D v) + C*(p e)^2 := by
    rw [mul_left_comm]
    change p e*(K*(∑ σ, (rowWeight σ * pairHit σ e) * s σ)) = _
    have h := incidence_score_identity hm p e
    change K*(∑ σ, (rowWeight σ * pairHit σ e) * s σ) = W - (∑ v ∈ e.val,D v) + C*p e at h
    rw [h]
    ring
  change K*(∑ σ,rowWeight σ*(s σ)^2) = C*(∑ e,p e^2) + W^2 - ∑ v, (D v)^2
  rw [← diag, Finset.mul_sum]
  simp_rw [localEq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, d2, ← Finset.sum_mul, ← Finset.mul_sum]
  change W*W - _ + _ = _
  ring

/-- On the subspace of vanishing weighted degrees, the perfect-matching score
has a second moment proportional to the squared norm of the edge weights. -/
theorem zero_degree_perfect_weight_isometry {m : ℕ} (hm : 2 ≤ m) (r : Block m 2 → ℝ)
    (hD : ∀ v, (∑ e : Block m 2, if v ∈ e.val then r e else 0) = 0) :
    (∑ σ, rowWeight σ * (∑ e ∈ rowSample σ,r e)^2) =
      ((2*(m:ℝ)-2)/((2*m-1)*(2*m-3))) * ∑ e,r e^2 := by
  classical
  have total : (∑ v, ∑ e : Block m 2, if v ∈ e.val then r e else 0) = 2*∑ e,r e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter]
    simp [e.property,nsmul_eq_mul]
  simp_rw [hD] at total
  have hW : (∑ e,r e) = 0 := by simpa using total.symm
  have h := perfect_weight_second_moment hm r
  simp only [hD,hW,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero,sub_zero] at h
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hden : (2*(m:ℝ)-1)*(2*m-3) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  simpa only [mul_comm] using h

end PoissonRoute
