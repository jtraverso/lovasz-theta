module

public import Poisson.BlockLaw
public import Poisson.LawCriterion

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

abbrev Block (m q : ℕ) := {b : Finset (Fin m × Fin q) // b.card = q}

def blockDisjoint {m q : ℕ} (a b : Block m q) : Prop := Disjoint a.val b.val

noncomputable def blockPoints {m q : ℕ} (b : Block m q) : Fin q ≃ b.val :=
  (Finset.equivFinOfCardEq b.property).symm

def fillsRow {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q))
    (b : Block m q) (j : Fin m) (π : Equiv.Perm (Fin q)) : Prop :=
  ∀ u, σ ((blockPoints b u).val) = (j, π u)

/-- The partition sampled by a uniform labelling. Each observed q-set is a whole row. -/
noncomputable def rowSample {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) : Finset (Block m q) := by
  classical
  exact Finset.univ.filter fun b => ∃ j π, fillsRow σ b j π

noncomputable def rowWeight {m q : ℕ} (_ : Equiv.Perm (Fin m × Fin q)) : ℝ :=
  1 / (Nat.card (Equiv.Perm (Fin m × Fin q)) : ℝ)

private theorem mem_rowSample {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) (b : Block m q) :
    b ∈ rowSample σ ↔ ∃ j π, fillsRow σ b j π := by
  classical
  simp [rowSample]

private theorem row_iff {m q : ℕ} {σ : Equiv.Perm (Fin m × Fin q)} {b : Block m q}
    {j : Fin m} {π : Equiv.Perm (Fin q)} (h : fillsRow σ b j π) (x : Fin m × Fin q) :
    x ∈ b.val ↔ (σ x).1 = j := by
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := (blockPoints b).surjective ⟨x, hx⟩
    have hval : (blockPoints b u).val = x := congrArg Subtype.val hu
    rw [← hval]
    exact congrArg Prod.fst (h u)
  · intro hx
    let u := π.symm (σ x).2
    have hval : (blockPoints b u).val = x := by
      apply σ.injective
      rw [h u]
      apply Prod.ext
      · exact hx.symm
      · exact π.apply_symm_apply _
    rw [← hval]
    exact (blockPoints b u).property

private theorem distinct_rows {m q : ℕ} {σ : Equiv.Perm (Fin m × Fin q)}
    {a b : Block m q} {j k : Fin m} {π ρ : Equiv.Perm (Fin q)}
    (ha : fillsRow σ a j π) (hb : fillsRow σ b k ρ) (hne : a ≠ b) : j ≠ k := by
  intro he
  apply hne
  apply Subtype.ext
  ext x
  rw [row_iff ha, row_iff hb, he]

theorem rowSample_compatible {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q))
    (T : Finset (Block m q)) (hT : T ⊆ rowSample σ) : pairCompatible blockDisjoint T := by
  intro a ha b hb hne
  obtain ⟨j,π,hj⟩ := (mem_rowSample σ a).mp (hT ha)
  obtain ⟨k,ρ,hk⟩ := (mem_rowSample σ b).mp (hT hb)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact distinct_rows hj hk hne (((row_iff hj x).mp hx).symm.trans ((row_iff hk x).mp hy))

private noncomputable def listed {m q : ℕ} (T : Finset (Block m q)) (i : Fin T.card) :
    Block m q := (T.equivFin.symm i).val

private theorem listed_mem {m q : ℕ} (T : Finset (Block m q)) (i : Fin T.card) :
    listed T i ∈ T := (T.equivFin.symm i).property

private theorem listed_injective {m q : ℕ} (T : Finset (Block m q)) :
    Function.Injective (listed T) := by
  intro i j h
  exact T.equivFin.symm.injective (Subtype.ext h)

private noncomputable def markedVertices {m q : ℕ} (T : Finset (Block m q))
    (hc : pairCompatible blockDisjoint T) : (Fin T.card × Fin q) ↪ (Fin m × Fin q) where
  toFun z := (blockPoints (listed T z.1) z.2).val
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change (blockPoints (listed T i) u).val = (blockPoints (listed T j) v).val at h
    have hij : i = j := by
      by_contra hn
      have hd := hc _ (listed_mem T i) _ (listed_mem T j) (fun e => hn (listed_injective T e))
      exact Finset.disjoint_left.mp hd (blockPoints (listed T i) u).property
        (by rw [h]; exact (blockPoints (listed T j) v).property)
    subst j
    have huv := (blockPoints (listed T i)).injective (Subtype.ext h)
    subst v
    rfl

private theorem rowEvent_eq {m q : ℕ} (T : Finset (Block m q))
    (hc : pairCompatible blockDisjoint T) :
    {σ : Equiv.Perm (Fin m × Fin q) | T ⊆ rowSample σ} =
      includesMarkedBlocks (markedVertices T hc) := by
  classical
  ext σ
  change (T ⊆ rowSample σ) ↔
    ∃ data, @blockPlacement (Fin T.card) (Fin m) (Fin q) data =
      permRestriction (markedVertices T hc) σ
  constructor
  · intro hT
    have hall (i : Fin T.card) := (mem_rowSample σ (listed T i)).mp (hT (listed_mem T i))
    choose j π hj using hall
    have hinj : Function.Injective j := by
      intro i k he
      by_contra hne
      exact distinct_rows (hj i) (hj k) (fun e => hne (listed_injective T e)) he
    refine ⟨(⟨j,hinj⟩,π), ?_⟩
    apply DFunLike.ext
    intro z
    exact (hj z.1 z.2).symm
  · rintro ⟨⟨j,π⟩, he⟩ b hb
    obtain ⟨i,hi⟩ := T.equivFin.symm.surjective ⟨b,hb⟩
    have hbi : listed T i = b := congrArg Subtype.val hi
    rw [← hbi]
    apply (mem_rowSample σ _).mpr
    refine ⟨j i,π i,?_⟩
    intro u
    exact (DFunLike.congr_fun he (i,u)).symm

/-- Any disjoint marked collection fits into the number of available rows. -/
theorem block_rank_le {m q : ℕ} (hq : 0 < q) (T : Finset (Block m q))
    (hc : pairCompatible blockDisjoint T) : T.card ≤ m := by
  have h := Fintype.card_le_of_embedding (markedVertices T hc)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact Nat.le_of_mul_le_mul_right h hq

private theorem blockProfile_count_eq (q m i : ℕ) :
    blockProfile q m i = (((m-i)*q-1).choose (q-1) : ℝ) := by
  unfold blockProfile
  rw [Nat.sub_mul]
  have hx : q*m-1-q*i=m*q-i*q-1 := by
    rw [Nat.mul_comm q m, Nat.mul_comm q i]
    omega
  rw [hx]

theorem blocks_inclusionMass {m q : ℕ} (hq : 0 < q) (T : Finset (Block m q))
    [Decidable (pairCompatible blockDisjoint T)] :
    inclusionMass rowWeight rowSample T =
      if pairCompatible blockDisjoint T then 1 / ∏ i ∈ Finset.range T.card, blockProfile q m i
      else 0 := by
  classical
  by_cases hc : pairCompatible blockDisjoint T
  · rw [ite_eq_left hc]
    have hc0 := equipartition_inclusion_product hq (block_rank_le hq T hc) (markedVertices T hc)
    rw [← rowEvent_eq T hc] at hc0
    let A : Set (Equiv.Perm (Fin m × Fin q)) := {σ | T ⊆ rowSample σ}
    let evt := Finset.univ.filter (fun σ : Equiv.Perm (Fin m × Fin q) => T ⊆ rowSample σ)
    have hcard : evt.card = Nat.card A := by
      calc
        _ = Fintype.card {σ : Equiv.Perm (Fin m × Fin q) // T ⊆ rowSample σ} :=
          (Fintype.card_subtype _).symm
        _ = _ := Nat.card_eq_fintype_card.symm
    have hmass : inclusionMass rowWeight rowSample T =
        (Nat.card A : ℝ) / (Nat.card (Equiv.Perm (Fin m × Fin q)) : ℝ) := by
      unfold inclusionMass rowWeight
      rw [← Finset.sum_filter]
      change (∑ _σ ∈ evt, (1 : ℝ) / _) = _
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    rw [hmass]
    have hreal : (Nat.card A : ℝ) * (∏ i ∈ Finset.range T.card, blockProfile q m i) =
        (Nat.card (Equiv.Perm (Fin m × Fin q)) : ℝ) := by
      simp_rw [blockProfile_count_eq]
      exact_mod_cast hc0
    have hN : (0 : ℝ) < Nat.card (Equiv.Perm (Fin m × Fin q)) := by
      exact_mod_cast Nat.card_pos
    have hB : 0 < ∏ i ∈ Finset.range T.card, blockProfile q m i := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (Nat.card A : ℝ) by positivity) h
      linarith
    apply (div_eq_div_iff (ne_of_gt hN) (ne_of_gt hB)).mpr
    simpa using hreal
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro σ _
    exact ite_eq_right (fun ht => hc (rowSample_compatible σ T ht))

/-- Finite positive-test Poisson domination for the actual uniform equipartition law.
    K is any maximum disjoint subfamily of H. -/
private theorem equipartition_poisson_of_positive_rank {q m : ℕ} (hq : 0 < q)
    (H K : Finset (Block m q)) (hKH : K ⊆ H) (hK : pairCompatible blockDisjoint K)
    (hrank : ∀ T ⊆ H, pairCompatible blockDisjoint T → T.card ≤ K.card) (hs : 0 < K.card) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      ((K.card:ℝ)-1)*blockProfile q m 0 ≤ (K.card:ℝ)*blockProfile q m 1 := by
  classical
  have hsm := block_rank_le hq K hK
  have hp (i : ℕ) (hi : i < K.card) : 0 < blockProfile q m i := by
    rw [blockProfile_count_eq]
    have hk : 1 ≤ m-i := by omega
    have hqle := Nat.mul_le_mul_right q hk
    simp only [Nat.one_mul] at hqle
    exact_mod_cast Nat.choose_pos (show q-1 ≤ (m-i)*q-1 by omega)
  apply finite_law_poisson_iff rowWeight rowSample H K blockDisjoint
    (blockProfile q m) hKH hK hrank hs (hp 0 hs)
    (fun i => by unfold blockProfile; positivity) hp
  · intro i hi
    have hfit' := Nat.mul_lt_mul_of_pos_left (show i + 1 < m by omega) hq
    have hfit : q * (i+1) ≤ q*m-1 := by omega
    simpa [blockProfile] using (reverse_step_loss (choose_convexSteps (q-1)) hfit)
  · intro T _
    exact blocks_inclusionMass hq T

private theorem row_weight_normalized (m q : ℕ) :
    (∑ σ : Equiv.Perm (Fin m × Fin q), rowWeight σ) = 1 := by
  have hc : (Fintype.card (Equiv.Perm (Fin m × Fin q)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, hc]

/-- The equipartition criterion also covers empty observations, singleton blocks,
and the zero-size block convention used by `rowSample`. -/
theorem equipartition_poisson_iff_all {q m : ℕ} (H K : Finset (Block m q))
    (hKH : K ⊆ H) (hK : pairCompatible blockDisjoint K)
    (hrank : ∀ T ⊆ H, pairCompatible blockDisjoint T → T.card ≤ K.card) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      ((K.card:ℝ)-1)*blockProfile q m 0 ≤ (K.card:ℝ)*blockProfile q m 1 := by
  classical
  by_cases hq : q = 0
  · subst q
    have hb (i : ℕ) : blockProfile 0 m i = 1 := by simp [blockProfile]
    simp only [hb, div_one, mul_one, sub_le_self, zero_le_one, iff_true]
    intro a ha
    unfold transform
    rw [one_mul, Real.exp_sum]
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin m × Fin 0), rowWeight σ * ∏ e ∈ H, Real.exp (a e) := by
        apply Finset.sum_le_sum
        intro σ _
        apply mul_le_mul_of_nonneg_left _ (by unfold rowWeight; positivity)
        apply Finset.prod_le_prod₀
        · intro e _
          split_ifs <;> linarith only [ha e]
        · intro e _
          split_ifs
          · simpa [add_comm] using Real.add_one_le_exp (a e)
          · simpa using Real.one_le_exp (ha e)
      _ = _ := by rw [← Finset.sum_mul, row_weight_normalized, one_mul]
  by_cases hs : 0 < K.card
  · exact equipartition_poisson_of_positive_rank (by omega) H K hKH hK hrank hs
  have hk : K.card = 0 := by omega
  have he : H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hsing : pairCompatible blockDisjoint {e} := by
      intro i hi j hj h
      simp only [Finset.mem_singleton] at hi hj
      exact (h (hi.trans hj.symm)).elim
    have := hrank {e} (Finset.singleton_subset_iff.mpr he) hsing
    simp [hk] at this
  apply iff_of_true
  · rw [he]
    exact poissonOn_empty _ _ (row_weight_normalized m q) _
  · simp [hk, blockProfile]

set_option linter.unusedVariables false in
/-- The original positive-rank interface is a corollary of the unrestricted criterion. -/
theorem equipartition_poisson_iff {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (H K : Finset (Block m q)) (hKH : K ⊆ H) (hK : pairCompatible blockDisjoint K)
    (hrank : ∀ T ⊆ H, pairCompatible blockDisjoint T → T.card ≤ K.card) (hs : 0 < K.card) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      ((K.card:ℝ)-1)*blockProfile q m 0 ≤ (K.card:ℝ)*blockProfile q m 1 :=
  equipartition_poisson_iff_all H K hKH hK hrank

end PoissonRoute
