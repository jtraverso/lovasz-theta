module
public import Poisson.GeneralMassRay
public import Poisson.HypothesisOptimization

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

abbrev LayerSample (r : ℕ) := Equiv.Perm (Fin r × Fin 2) × Option (Fin r × Fin 2)
variable {r : ℕ}

/-- Double counting the hits of a fixed test as a sum of edge weights. -/
private theorem hit_sum_by_edges {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block r 2)) (F : Finset (Block r 2)) :
    (∑ ω, w ω * (((M ω) ∩ F).card : ℝ)) =
      ∑ e ∈ F, ∑ ω, if e ∈ M ω then w ω else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, nsmul_eq_mul, mul_comm]

private theorem card_edges (r : ℕ) : (Fintype.card (Block r 2) : ℕ) = r*(2*r-1) := by
  simp [Block,Fintype.card_prod,Nat.choose_two_right]
  rw [show r*2*(r*2-1) = (r*(2*r-1))*2 by rw [mul_comm 2 r]; ac_rfl]
  omega

/-- On a uniform perfect matching retain all r edges with probability μ−(r−1),
and otherwise erase the edge incident to a uniformly chosen vertex. -/
noncomputable def generalLayerWeight (μ : ℝ) (ω : LayerSample r) : ℝ :=
  rowWeight ω.1 * ω.2.elim (μ-((r:ℝ)-1)) (fun _ => ((r:ℝ)-μ)/(2*r))

private theorem layer_nonnegative {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ (r:ℝ))
    (ω : LayerSample r) : 0 ≤ generalLayerWeight (r:=r) μ ω := by
  rcases ω with ⟨σ,_|v⟩
  · exact mul_nonneg (by unfold rowWeight; positivity) (sub_nonneg.mpr h2)
  · exact mul_nonneg (by unfold rowWeight; positivity) (div_nonneg (sub_nonneg.mpr h3) (by positivity))

noncomputable def generalLayerEdges (ω : LayerSample r) : Finset (Block r 2) := by
  classical
  exact ω.2.elim (rowSample ω.1) (fun v => (rowSample ω.1).filter (fun e => v ∉ e.val))

theorem general_layer_matching (ω : LayerSample r) :
    pairCompatible blockDisjoint (generalLayerEdges (r:=r) ω) := by
  classical
  apply rowSample_compatible ω.1
  rcases ω with ⟨σ, _ | v⟩
  · exact le_rfl
  · exact Finset.filter_subset _ _

private theorem survive_deletion (T : Finset (Block r 2)) (σ : Equiv.Perm (Fin r × Fin 2))
    (v : (Fin r × Fin 2)) : T ⊆ generalLayerEdges (σ,some v) ↔
      T ⊆ rowSample σ ∧ v ∉ T.biUnion Subtype.val := by
  classical
  change T ⊆ (rowSample σ).filter _ ↔ _
  constructor
  · intro h
    refine ⟨fun e he => (Finset.mem_filter.mp (h he)).1, ?_⟩
    intro hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp (h he)).2 hve
  · rintro ⟨h,hv⟩ e he
    exact Finset.mem_filter.mpr ⟨h he, fun hve => hv (Finset.mem_biUnion.mpr ⟨e,he,hve⟩)⟩

private noncomputable def layerInclusion (r : ℕ) (μ : ℝ) (j : ℕ) : ℝ :=
  (1-(j:ℝ)*((r:ℝ)-μ)/r) / ∏ i ∈ Finset.range j, blockProfile 2 r i

private theorem layer_inclusion (hr : 2 ≤ r) (μ : ℝ) (T : Finset (Block r 2)) [Decidable (pairCompatible blockDisjoint T)] :
    inclusionMass (generalLayerWeight (r:=r) μ) generalLayerEdges T =
      if pairCompatible blockDisjoint T then layerInclusion r μ T.card else 0 := by
  classical
  let D := T.biUnion Subtype.val
  have hD : (∑ v : (Fin r × Fin 2), if v ∉ D then (1:ℝ) else 0) = 2*(r:ℝ) - (D.card:ℝ) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v => v ∉ D) = Finset.univ \ D := by ext v; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ D))]
    simp [Fintype.card_prod, mul_comm]
  have hmass : inclusionMass (generalLayerWeight (r:=r) μ) generalLayerEdges T =
      inclusionMass rowWeight rowSample T * (μ-((r:ℝ)-1) + (2*(r:ℝ)-(D.card:ℝ))*(((r:ℝ)-μ)/(2*r))) := by
    unfold inclusionMass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_option]
    change (if T ⊆ rowSample σ then rowWeight σ * (μ-((r:ℝ)-1)) else 0) +
      (∑ v : (Fin r × Fin 2), if T ⊆ generalLayerEdges (σ,some v) then rowWeight σ*(((r:ℝ)-μ)/(2*r)) else 0) = _
    simp_rw [survive_deletion]
    by_cases hs : T ⊆ rowSample σ
    · simp only [hs,ite_true,true_and]
      change rowWeight σ*(μ-((r:ℝ)-1)) +
        (∑ v : (Fin r × Fin 2), if v ∉ D then rowWeight σ*(((r:ℝ)-μ)/(2*r)) else 0) = _
      simp_rw [show ∀ v : (Fin r × Fin 2), (if v ∉ D then rowWeight σ*(((r:ℝ)-μ)/(2*r)) else 0) =
          (rowWeight σ*(((r:ℝ)-μ)/(2*r)))*(if v ∉ D then 1 else 0) by intro v; split <;> simp]
      rw [← Finset.mul_sum,hD]
      ring
    · simp [hs]
  rw [hmass, blocks_inclusionMass (by decide : 0 < 2) T]
  split_ifs with ht
  · have hc : D.card = T.card * 2 := by
      change (T.biUnion Subtype.val).card = _
      have hd : (T : Set (Block r 2)).PairwiseDisjoint (fun e => e.val) :=
        fun _ he _ hf h => ht _ he _ hf h
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _e ∈ T, 2 := Finset.sum_congr rfl fun e _ => e.property
        _ = _ := by simp
    have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    simp only [hc, Nat.cast_mul, Nat.cast_ofNat, layerInclusion]
    field_simp [hr']
    ring
  · simp

/-- Exact scalar characterization for the explicit adjacent-layer law. -/
theorem general_layer_poisson_iff (hr : 2 ≤ r) {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ (r:ℝ)) :
    (∀ a : Block r 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (generalLayerWeight (r:=r) μ) generalLayerEdges Finset.univ a ≤
        Real.exp ((μ/((r:ℝ)*(2*r-1)))*∑ e, a e)) ↔
    ∀ t : ℝ, 0 ≤ t → generalLayerRay r μ t ≤ Real.exp (μ*t/(2*(r:ℝ)-1)) := by
  classical
  let K := rowSample (1 : Equiv.Perm (Fin r × Fin 2))
  have hk : K.card = r := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition _)
  have hK : pairCompatible blockDisjoint K := rowSample_compatible _ _ le_rfl
  have hrow (t : ℝ) : transform (generalLayerWeight (r:=r) μ) generalLayerEdges K (fun _ => t) =
      generalLayerRay r μ t := by
    rw [transform_constant_on_disjoint _ _ K (layerInclusion r μ) t (fun T hT => by
      rw [layer_inclusion hr,ite_eq_left (show pairCompatible blockDisjoint T from
        fun e he f hf h => hK e (hT he) f (hT hf) h)])]
    rw [hk]
    unfold generalLayerRay
    exact Finset.sum_congr rfl fun j _ => by unfold layerInclusion; ring
  have hh := benchmark_iff_maximum_ray (generalLayerWeight (r:=r) μ) generalLayerEdges Finset.univ K blockDisjoint
    (fun T _ => Finset.sum_nonneg fun ω _ => by
      split <;> first | exact layer_nonnegative h2 h3 _ | exact le_rfl)
    (Finset.subset_univ _) hK (fun T _ hT => by rw [hk]; exact block_rank_le (by decide : 0 < 2) T hT)
    (layerInclusion r μ) (fun T _ => layer_inclusion hr μ T) (fun x => Real.exp ((μ/((r:ℝ)*(2*r-1)))*x))
  simp only [Finset.mem_univ,forall_const,hrow,hk] at hh
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs (t : ℝ) : (μ/((r:ℝ)*(2*r-1)))*((r:ℝ)*t)=μ*t/(2*(r:ℝ)-1) := by
    field_simp [hr']
  simpa only [hs] using hh

theorem general_layer_parameters (hr : 2 ≤ r) {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ (r:ℝ)) :
    (∀ ω, 0 ≤ generalLayerWeight (r:=r) μ ω) ∧ (∑ ω, generalLayerWeight (r:=r) μ ω) = 1 ∧
    (∀ ω, pairCompatible blockDisjoint (generalLayerEdges (r:=r) ω)) ∧
    (∀ e : Block r 2, inclusionMass (generalLayerWeight (r:=r) μ) generalLayerEdges {e} = μ/((r:ℝ)*(2*r-1))) ∧
    (∑ ω, generalLayerWeight (r:=r) μ ω * ((generalLayerEdges (r:=r) ω).card:ℝ)) = μ := by
  classical
  have hnorm : (∑ ω, generalLayerWeight (r:=r) μ ω) = 1 := by
    simpa [inclusionMass, pairCompatible, layerInclusion] using layer_inclusion (r:=r) hr μ ∅
  have hp (e : Block r 2) : inclusionMass (generalLayerWeight (r:=r) μ) generalLayerEdges {e} = μ/((r:ℝ)*(2*r-1)) := by
    rw [layer_inclusion hr]
    have hZ : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    simp [pairCompatible,layerInclusion,blockProfile, Nat.cast_sub (by omega : 1 ≤ 2*r)]
    field_simp [hZ]
    ring
  refine ⟨layer_nonnegative h2 h3,hnorm,general_layer_matching (r:=r),hp,?_⟩
  have h := hit_sum_by_edges (generalLayerWeight (r:=r) μ) generalLayerEdges Finset.univ
  simp only [Finset.inter_univ] at h
  rw [h]
  have hpe (e : Block r 2) : (∑ ω, if e ∈ generalLayerEdges (r:=r) ω then generalLayerWeight (r:=r) μ ω else 0) = μ/((r:ℝ)*(2*r-1)) := by
    simpa [inclusionMass] using hp e
  simp only [hpe,Finset.sum_const,Finset.card_univ,card_edges r,nsmul_eq_mul]
  have hZ : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hB : 2*(r:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*r)]
  field_simp [hZ, hB, show (r:ℝ)*2-1 ≠ 0 by rwa [mul_comm]]



end PoissonRoute
