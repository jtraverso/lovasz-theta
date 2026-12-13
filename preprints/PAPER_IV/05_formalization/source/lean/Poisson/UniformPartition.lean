module

public import Poisson.Equipartition

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- An unordered partition is a disjoint family covering every vertex.
The block type enforces cardinality q for every member. -/
def IsUnorderedPartition {m q : ℕ} (F : Finset (Block m q)) : Prop :=
  pairCompatible blockDisjoint F ∧ F.biUnion Subtype.val = Finset.univ

private def rowVertices {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) (j : Fin m) :
    Fin q ↪ (Fin m × Fin q) where
  toFun u := σ.symm (j,u)
  inj' := by
    intro u v h
    exact congrArg Prod.snd (σ.symm.injective h)

private def explicitRow {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) (j : Fin m) :
    Block m q := ⟨Finset.univ.map (rowVertices σ j), by simp⟩

private theorem mem_explicitRow {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q))
    (j : Fin m) (x : Fin m × Fin q) :
    x ∈ (explicitRow σ j).val ↔ (σ x).1 = j := by
  change x ∈ Finset.univ.map (rowVertices σ j) ↔ _
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
    change σ.symm (j,u) = x at hu
    rw [← hu, σ.apply_symm_apply]
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨(σ x).2, Finset.mem_univ _, ?_⟩
    change σ.symm (j,(σ x).2) = x
    rw [← h]
    exact σ.symm_apply_apply x

private theorem explicitRow_selected {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q))
    (j : Fin m) : explicitRow σ j ∈ rowSample σ := by
  classical
  let b := explicitRow σ j
  have hrow (u : Fin q) : (σ (blockPoints b u).val).1 = j :=
    (mem_explicitRow σ j _).mp (blockPoints b u).property
  let e : Fin q ↪ Fin q := ⟨fun u => (σ (blockPoints b u).val).2, by
    intro u v huv
    apply (blockPoints b).injective
    apply Subtype.ext
    apply σ.injective
    exact Prod.ext ((hrow u).trans (hrow v).symm) huv⟩
  unfold rowSample
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, j, e.equivOfFiniteSelfEmbedding, ?_⟩
  intro u
  apply Prod.ext (hrow u)
  change e u = e.equivOfFiniteSelfEmbedding u
  exact (DFunLike.congr_fun e.toEmbedding_equivOfFiniteSelfEmbedding u).symm

/-- Every permutation outcome is a genuine unordered partition. -/
theorem rowSample_partition {m q : ℕ} (σ : Equiv.Perm (Fin m × Fin q)) :
    IsUnorderedPartition (rowSample σ) := by
  refine ⟨rowSample_compatible σ _ (fun _ h => h), ?_⟩
  apply Finset.eq_univ_of_forall
  intro x
  apply Finset.mem_biUnion.mpr
  refine ⟨explicitRow σ (σ x).1, explicitRow_selected σ _, ?_⟩
  exact (mem_explicitRow σ _ x).mpr rfl

/-- All genuine partitions have exactly m members, by summing their disjoint blocks. -/
theorem unorderedPartition_card {m q : ℕ} (hq : 0 < q) {F : Finset (Block m q)}
    (hF : IsUnorderedPartition F) : F.card = m := by
  have hp : (F : Set (Block m q)).PairwiseDisjoint Subtype.val := hF.1
  have hs := Finset.card_biUnion hp
  rw [hF.2] at hs
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hs
  have hqsum : (∑ b ∈ F, b.val.card) = F.card*q := by
    calc
      _ = ∑ _b ∈ F, q := Finset.sum_congr rfl (fun b _ => b.property)
      _ = _ := by simp
  exact Nat.eq_of_mul_eq_mul_right hq (hs.trans hqsum).symm

/-- Probability of an individual unordered partition under uniform relabelling. -/
noncomputable def partitionPointMass {m q : ℕ} (F : Finset (Block m q)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m × Fin q), if rowSample σ = F then rowWeight σ else 0

/-- All unordered partitions carry the same explicit point mass. -/
theorem partitionPointMass_eq {m q : ℕ} (hq : 0 < q) {F : Finset (Block m q)}
    (hF : IsUnorderedPartition F) :
    partitionPointMass F = 1 / ∏ i ∈ Finset.range m, blockProfile q m i := by
  classical
  have hcard := unorderedPartition_card hq hF
  have he (σ : Equiv.Perm (Fin m × Fin q)) : F ⊆ rowSample σ ↔ rowSample σ = F := by
    constructor
    · intro h
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le h
      rw [unorderedPartition_card hq (rowSample_partition σ), hcard]
    · intro h
      rw [h]
  calc
    _ = inclusionMass rowWeight rowSample F := by
      unfold inclusionMass partitionPointMass
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : F ⊆ rowSample σ
      · simp only [ite_eq_left h, ite_eq_left ((he σ).mp h)]
      · simp only [ite_eq_right h, ite_eq_right (fun heq => h ((he σ).mpr heq))]
    _ = _ := by rw [blocks_inclusionMass hq F, ite_eq_left hF.1, hcard]

/-- The pushforward has full support on the space of unordered partitions. -/
theorem partitionPointMass_pos {m q : ℕ} (hq : 0 < q) {F : Finset (Block m q)}
    (hF : IsUnorderedPartition F) : 0 < partitionPointMass F := by
  rw [partitionPointMass_eq hq hF]
  apply one_div_pos.mpr
  apply Finset.prod_pos
  intro i hi
  have him := Finset.mem_range.mp hi
  have hmul : q * (i+1) ≤ q*m := Nat.mul_le_mul_left q (by omega)
  rw [Nat.mul_succ] at hmul
  have hk : q-1 ≤ q*m-1-q*i := by omega
  unfold blockProfile
  exact_mod_cast Nat.choose_pos hk

theorem rowSample_surjective_on_partitions {m q : ℕ} (hq : 0 < q)
    {F : Finset (Block m q)} (hF : IsUnorderedPartition F) :
    ∃ σ, rowSample σ = F := by
  by_contra! hn
  have hzero : partitionPointMass F = 0 := by
    unfold partitionPointMass
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right (hn σ)
  exact (ne_of_gt (partitionPointMass_pos hq hF)) hzero

/-- Literal pushforward equality with the uniform distribution on all unordered partitions. -/
theorem equipartition_pushforward_uniform {m q : ℕ} (hq : 0 < q) {F : Finset (Block m q)}
    (hF : IsUnorderedPartition F) :
    partitionPointMass F = 1 / (Nat.card {G : Finset (Block m q) // IsUnorderedPartition G} : ℝ) := by
  classical
  let P := {G : Finset (Block m q) // IsUnorderedPartition G}
  let : Fintype P := Fintype.ofFinite P
  let : Nonempty P := ⟨⟨F,hF⟩⟩
  let c := 1 / ∏ i ∈ Finset.range m, blockProfile q m i
  have hpoint (G : P) : partitionPointMass G.val = c := partitionPointMass_eq hq G.property
  have hone (σ : Equiv.Perm (Fin m × Fin q)) :
      (∑ G : P, if rowSample σ = G.val then rowWeight σ else 0) = rowWeight σ := by
    let U : P := ⟨rowSample σ,rowSample_partition σ⟩
    have he (G : P) : rowSample σ = G.val ↔ G = U :=
      ⟨fun h => Subtype.ext h.symm, fun h => by subst G; rfl⟩
    calc
      _ = ∑ G : P, if G = U then rowWeight σ else 0 := by
        apply Finset.sum_congr rfl
        intro G _
        by_cases h : G = U
        · simp only [ite_eq_left h, ite_eq_left ((he G).mpr h)]
        · simp only [ite_eq_right h, ite_eq_right (fun heq => h ((he G).mp heq))]
      _ = _ := Fintype.sum_ite_eq' U (fun _ => rowWeight σ)
  have hperm : (Fintype.card (Equiv.Perm (Fin m × Fin q)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ G : P, partitionPointMass G.val) = 1 := by
    unfold partitionPointMass
    rw [Finset.sum_comm]
    simp_rw [hone]
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, hperm]
  have hc : (Nat.card P : ℝ) * c = 1 := by
    simpa [hpoint, Nat.card_eq_fintype_card, nsmul_eq_mul] using hsum
  have hcard : (Nat.card P : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.card_pos (α := P)))
  change partitionPointMass F = 1 / (Nat.card P : ℝ)
  rw [hpoint (⟨F,hF⟩ : P)]
  apply (eq_div_iff hcard).mpr
  simpa only [mul_comm] using hc

end PoissonRoute
