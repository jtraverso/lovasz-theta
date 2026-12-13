module
public import Poisson.HypothesisOptimization
public import Poisson.UniformPartition

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- Uniform perfect matching on eight vertices, retained in full with probability
41/160, otherwise after one uniformly random edge is erased. These are its
inclusion probabilities for a prescribed disjoint family of size r (0 ≤ r ≤ 4). -/
noncomputable def retainedEightInclusion (r : ℕ) : ℝ :=
  (1 - (r:ℝ)*(1-41/160)/4) / ∏ i ∈ Finset.range r, ((7-2*i : ℕ):ℝ)

/-- Homogenization of the degree-six residual after Taylor comparison and
cancelling the double zero at zero. The variables are the numerator and
denominator of the activity in homogeneous coordinates. -/
private noncomputable def retainedEightSlackHom (x y : ℝ) : ℝ :=
    1297/2508800 * y^6
    - 577319/8429568000 * x*y^5
    - 18483060319/37764464640000 * x^2*y^4
    + 38387392786601/211481001984000000 * x^3*y^3
    + 19999831641819121/1421152333332480000000 * x^4*y^2
    + 10419912285387762041/11141834293326643200000000 * x^5*y
    + 5428774300687024023361/99830835268206723072000000000 * x^6

private noncomputable abbrev retainedEightSlack (t : ℝ) := retainedEightSlackHom t 1

/-- On [a,b] the substitution with nonnegative barycentric coordinates
u=t−a and v=b−t lets Lean check every Bernstein coefficient by normalization. -/
private theorem slack_interval (a b t : ℝ) (hab : a < b) (ha : a ≤ t) (hb : t ≤ b)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      0 ≤ retainedEightSlackHom (b*u+a*v) (u+v)) : 0 ≤ retainedEightSlack t := by
  have hI := h (t-a) (b-t) (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rw [show b*(t-a)+a*(b-t) = (b-a)*t by ring,
      show (t-a)+(b-t) = b-a by ring] at hI
  have hscale : retainedEightSlackHom ((b-a)*t) (b-a) = (b-a)^6 * retainedEightSlack t := by
    unfold retainedEightSlack retainedEightSlackHom
    ring
  rw [hscale] at hI
  exact nonneg_of_mul_nonneg_right hI (pow_pos (sub_pos.mpr hab) 6)

private theorem slack_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ retainedEightSlack t := by
  by_cases h0 : t ≤ 1
  · apply slack_interval 0 1 t (by norm_num) ht h0
    intro u v hu hv
    unfold retainedEightSlackHom
    ring_nf
    positivity
  by_cases h1 : t ≤ (3/2:ℝ)
  · apply slack_interval 1 (3/2) t (by norm_num) (le_of_not_ge h0) h1
    intro u v hu hv
    unfold retainedEightSlackHom
    ring_nf
    positivity
  by_cases h2 : t ≤ (13/8:ℝ)
  · apply slack_interval (3/2) (13/8) t (by norm_num) (le_of_not_ge h1) h2
    intro u v hu hv
    unfold retainedEightSlackHom
    ring_nf
    positivity
  by_cases h3 : t ≤ (7/4:ℝ)
  · apply slack_interval (13/8) (7/4) t (by norm_num) (le_of_not_ge h2) h3
    intro u v hu hv
    unfold retainedEightSlackHom
    ring_nf
    positivity
  by_cases h4 : t ≤ 2
  · apply slack_interval (7/4) 2 t (by norm_num) (le_of_not_ge h3) h4
    intro u v hu hv
    unfold retainedEightSlackHom
    ring_nf
    positivity
  have htail (u : ℝ) (hu : 0 ≤ u) : 0 ≤ retainedEightSlack (2+u) := by
    unfold retainedEightSlack retainedEightSlackHom
    ring_nf
    positivity
  simpa using htail (t-2) (sub_nonneg.mpr (le_of_not_ge h4))

/-- Exact positive-ray bound, including the range in which coefficientwise
factorial domination already fails. -/
theorem retained_eight_ray (t : ℝ) (ht : 0 ≤ t) :
    (∑ r ∈ Finset.range 5, (Nat.choose 4 r : ℝ)*retainedEightInclusion r*t^r) ≤
      Real.exp ((521/1120)*t) := by
  have hQ := slack_nonneg t ht
  apply (le_trans _ (Real.sum_le_exp_of_nonneg (n:=9) (show 0 ≤ (521/1120:ℝ)*t by positivity)))
  have hs := mul_nonneg (sq_nonneg t) hQ
  norm_num [Finset.sum_range_succ,Finset.prod_range_succ,retainedEightInclusion,
    Nat.choose,Nat.factorial] at *
  unfold retainedEightSlack retainedEightSlackHom at hs
  linarith only [hs]

abbrev EightVertex := Fin 4 × Fin 2
abbrev EightRetainedSample := Equiv.Perm EightVertex × Option EightVertex

noncomputable def eightRetainedWeight (ω : EightRetainedSample) : ℝ :=
  rowWeight ω.1 * ω.2.elim (41/160) (fun _ => 119/1280)

noncomputable def eightRetainedEdges (ω : EightRetainedSample) : Finset (Block 4 2) := by
  classical
  exact ω.2.elim (rowSample ω.1) (fun v => (rowSample ω.1).filter (fun e => v ∉ e.val))

theorem eightRetained_weight_nonneg (ω : EightRetainedSample) : 0 ≤ eightRetainedWeight ω := by
  rcases ω with ⟨σ, _ | v⟩ <;> simp only [eightRetainedWeight, rowWeight, Option.elim] <;> positivity

theorem eightRetained_matching (ω : EightRetainedSample) :
    pairCompatible blockDisjoint (eightRetainedEdges ω) := by
  classical
  apply rowSample_compatible ω.1
  rcases ω with ⟨σ, _ | v⟩
  · exact le_rfl
  · exact Finset.filter_subset _ _

private theorem survive_deletion (T : Finset (Block 4 2)) (σ : Equiv.Perm EightVertex)
    (v : EightVertex) : T ⊆ eightRetainedEdges (σ,some v) ↔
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

theorem eightRetained_inclusion (T : Finset (Block 4 2)) [Decidable (pairCompatible blockDisjoint T)] :
    inclusionMass eightRetainedWeight eightRetainedEdges T =
      if pairCompatible blockDisjoint T then retainedEightInclusion T.card else 0 := by
  classical
  let D := T.biUnion Subtype.val
  have hD : (∑ v : EightVertex, if v ∉ D then (1:ℝ) else 0) = 8 - (D.card:ℝ) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v => v ∉ D) = Finset.univ \ D := by ext v; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ D))]
    norm_num [Fintype.card_prod]
  have hmass : inclusionMass eightRetainedWeight eightRetainedEdges T =
      inclusionMass rowWeight rowSample T * (41/160 + (8-(D.card:ℝ))*(119/1280)) := by
    unfold inclusionMass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_option]
    change (if T ⊆ rowSample σ then rowWeight σ * (41/160) else 0) +
      (∑ v : EightVertex, if T ⊆ eightRetainedEdges (σ,some v) then rowWeight σ*(119/1280) else 0) = _
    simp_rw [survive_deletion]
    by_cases hs : T ⊆ rowSample σ
    · simp only [hs,ite_true,true_and]
      change rowWeight σ*(41/160) +
        (∑ v : EightVertex, if v ∉ D then rowWeight σ*(119/1280) else 0) = _
      simp_rw [show ∀ v : EightVertex, (if v ∉ D then rowWeight σ*(119/1280) else 0) =
          (rowWeight σ*(119/1280))*(if v ∉ D then 1 else 0) by intro v; split <;> simp]
      rw [← Finset.mul_sum,hD]
      ring
    · simp [hs]
  rw [hmass, blocks_inclusionMass (by decide : 0 < 2) T]
  split_ifs with ht
  · have hc : D.card = T.card * 2 := by
      change (T.biUnion Subtype.val).card = _
      have hd : (T : Set (Block 4 2)).PairwiseDisjoint (fun e => e.val) :=
        fun _ he _ hf h => ht _ he _ hf h
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _e ∈ T, 2 := Finset.sum_congr rfl fun e _ => e.property
        _ = _ := by simp
    simp [hc, retainedEightInclusion, blockProfile]
    ring
  · simp

/-- A fully specified probability law on partial matchings of eight labels,
with common edge marginal 521/4480. -/
theorem eightRetained_normalized : (∑ ω, eightRetainedWeight ω) = 1 := by
  classical
  simpa [inclusionMass, pairCompatible, retainedEightInclusion] using eightRetained_inclusion ∅

theorem eightRetained_marginal (e : Block 4 2) :
    inclusionMass eightRetainedWeight eightRetainedEdges {e} = 521/4480 := by
  classical
  rw [eightRetained_inclusion]
  norm_num [pairCompatible,retainedEightInclusion]

/-- The positive transform is dominated at its actual mean for every activity
on every observed edge set. -/
theorem eightRetained_poisson (a : Block 4 2 → ℝ) (ha : ∀ e, 0 ≤ a e) :
    transform eightRetainedWeight eightRetainedEdges Finset.univ a ≤
      Real.exp ((521/4480) * ∑ e, a e) := by
  classical
  let K := rowSample (1 : Equiv.Perm EightVertex)
  have hk : K.card = 4 := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition _)
  have hK : pairCompatible blockDisjoint K := rowSample_compatible _ _ le_rfl
  apply (benchmark_iff_maximum_ray eightRetainedWeight eightRetainedEdges Finset.univ K blockDisjoint
    (fun T _ => Finset.sum_nonneg fun ω _ => by
      split <;> first | exact eightRetained_weight_nonneg _ | exact le_rfl)
    (Finset.subset_univ _) hK (fun T _ hT => by rw [hk]; exact block_rank_le (by decide : 0 < 2) T hT)
    retainedEightInclusion (fun T _ => eightRetained_inclusion T)
    (fun x => Real.exp ((521/4480)*x))).2 _ a (fun e _ => ha e)
  intro t ht
  rw [transform_constant_on_disjoint _ _ K retainedEightInclusion t (fun T hT => by
    rw [eightRetained_inclusion,ite_eq_left (show pairCompatible blockDisjoint T from
      fun e he f hf h => hK e (hT he) f (hT hf) h)])]
  rw [hk]
  convert retained_eight_ray t ht using 1
  · exact Finset.sum_congr rfl fun r _ => by ring
  · congr 1
    push_cast
    ring

/-- The finite law attains total mass 521/160 under the 1/7 caps. -/
theorem eightRetained_mass : (∑ ω, eightRetainedWeight ω * ((eightRetainedEdges ω).card : ℝ)) =
    521/160 := by
  classical
  have h (ω : EightRetainedSample) : eightRetainedWeight ω * ((eightRetainedEdges ω).card : ℝ) =
      ∑ e : Block 4 2, if e ∈ eightRetainedEdges ω then eightRetainedWeight ω else 0 := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul,mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  have hcard : Fintype.card (Block 4 2) = 28 := by
    norm_num [Block, Fintype.card_prod, Nat.choose]
  have hm (e : Block 4 2) : (∑ ω, if e ∈ eightRetainedEdges ω then eightRetainedWeight ω else 0) =
      521/4480 := by simpa [inclusionMass] using eightRetained_marginal e
  simp_rw [hm]
  norm_num [hcard, nsmul_eq_mul]

/-- A feasible capped Poisson law on the edges of the eight-vertex complete
graph, with exactly specified marginals and expected cardinality. -/
theorem eight_retained_feasible :
    (∀ ω, 0 ≤ eightRetainedWeight ω) ∧
    (∑ ω, eightRetainedWeight ω) = 1 ∧
    (∀ ω, pairCompatible blockDisjoint (eightRetainedEdges ω)) ∧
    (∀ e : Block 4 2, inclusionMass eightRetainedWeight eightRetainedEdges {e} = 521/4480 ∧
      inclusionMass eightRetainedWeight eightRetainedEdges {e} ≤ 1/7) ∧
    (∑ ω, eightRetainedWeight ω * ((eightRetainedEdges ω).card : ℝ)) = 521/160 ∧
    (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform eightRetainedWeight eightRetainedEdges Finset.univ a ≤
        Real.exp ((521/4480) * ∑ e, a e)) := by
  exact ⟨eightRetained_weight_nonneg, eightRetained_normalized, eightRetained_matching,
    fun e => ⟨eightRetained_marginal e, by rw [eightRetained_marginal]; norm_num⟩,
    eightRetained_mass, eightRetained_poisson⟩


/-- Record the sampler in pointwise equations as well as its probability,
matching, marginal, mass and transform guarantees. -/
theorem eight_retained_explicit_law :
    ∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ σ, w (σ, none) = rowWeight σ * (41/160) ∧ M (σ, none) = rowSample σ) ∧
      (∀ σ v, w (σ, some v) = rowWeight σ * (119/1280) ∧
        M (σ, some v) = (rowSample σ).filter (fun e => v ∉ e.val)) ∧
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω) = 1 ∧
      (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e} = 521/4480 ∧ inclusionMass w M {e} ≤ 1/7) ∧
      (∑ ω, w ω * ((M ω).card : ℝ)) = 521/160 ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((521/4480) * ∑ e, a e)) := by
  refine ⟨eightRetainedWeight, eightRetainedEdges, fun _ => ⟨rfl,rfl⟩, ?_, eight_retained_feasible⟩
  intro σ v
  exact ⟨rfl, by classical exact Finset.filter_congr fun _ _ => Iff.rfl⟩

end PoissonRoute
