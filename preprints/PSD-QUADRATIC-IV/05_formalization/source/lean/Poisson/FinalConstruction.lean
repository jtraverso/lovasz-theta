module
public import Poisson.MassConstruction
public import Poisson.MassOptimization

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- The affine interpolation between the hitting polynomials of rows of
sizes three and four, expressed through expected size rather than the
probability of retaining the perfect matching. -/
noncomputable def eightLayerRay (μ u : ℝ) : ℝ :=
  1 + μ*u/7 + (3*μ-6)*u^2/35 + (3*μ-8)*u^3/105 + (μ-3)*u^4/105

private theorem layer_ray_row (S : Finset EightBlock) (hS : pairCompatible blockDisjoint S)
    (u : ℝ) (hu : 0 ≤ u) :
    eightLayerRay S.card u ≤
      ∑ σ : EightTestPerm, rowWeight σ * (1+u)^((S ∩ rowSample σ).card) := by
  rw [eight_uniform_hitting_polynomial S hS]
  have hs := block_rank_le (by decide : 0 < 2) S hS
  generalize hk : S.card = k at *
  interval_cases k <;> norm_num [eightLayerRay,blockProfile,Finset.sum_range_succ,
    Finset.prod_range_succ,Nat.choose] <;> nlinarith only [sq_nonneg u, pow_nonneg hu 3, sq_nonneg (u^2)]

/-- Every law on partial matchings has at least this average transform over
uniform perfect tests. For sizes three and four the interpolation is exact. -/
theorem eight_layer_ray_lower {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u) :
    eightLayerRay (∑ i, w i * ((M i).card : ℝ)) u ≤
      ∑ σ : EightTestPerm, rowWeight σ * ∑ i, w i * (1+u)^((M i ∩ rowSample σ).card) := by
  rw [eight_exchange_sums]
  let A := eightLayerRay 0 u
  let B := eightLayerRay 1 u - A
  have ha (z : ℝ) : eightLayerRay z u = A + z*B := by dsimp [A,B,eightLayerRay]; ring
  calc
    _ = ∑ i, w i*eightLayerRay ((M i).card:ℝ) u := by
      simp_rw [ha, mul_add]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul, ← mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (layer_ray_row _ (hM i) u hu) (hw i)

private theorem eight_layer_ray_forced {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i=1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i)) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ F, IsUnorderedPartition F → (∑ i, w i * (1+u)^((M i ∩ F).card)) ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/7)) :
    eightLayerRay (∑ i, w i*((M i).card:ℝ)) u ≤
      Real.exp ((∑ i, w i*((M i).card:ℝ))*u/7) := by
  have hl := eight_layer_ray_lower w M hw hn hM u hu
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun (σ : EightTestPerm) _ =>
    mul_le_mul_of_nonneg_left (h _ (rowSample_partition σ))
      (show 0 ≤ rowWeight σ by unfold rowWeight; positivity)
  rw [← Finset.sum_mul,eight_sum_row_weights,one_mul] at hh
  exact hl.trans hh

private theorem eight_layer_endpoint (z : ℝ) (hz : z = 26125/8023 ∨ z = 4) :
    Real.exp (z * (15811/10000) / 7) < eightLayerRay z (15811/10000) := by
  have h := Real.exp_bound' (x := (z * (15811/10000) / 7:ℝ)) (n := 16)
    (by rcases hz with rfl | rfl <;> norm_num) (by rcases hz with rfl | rfl <;> norm_num) (by decide)
  rcases hz with rfl | rfl
  all_goals
    norm_num [Finset.sum_range_succ,Nat.factorial,eightLayerRay] at h ⊢
    linarith only [h]

/-- Failure at both endpoints propagates across the whole mass interval by convexity. -/
theorem eight_layer_interval_obstruction {L μ u : ℝ} (hL4 : L < 4)
    (hl : L ≤ μ) (hh : μ ≤ 4) (hL : Real.exp (L*u/7) < eightLayerRay L u)
    (h4 : Real.exp (4*u/7) < eightLayerRay 4 u) :
    Real.exp (μ*u/7) < eightLayerRay μ u := by
  let t := (μ-L)/(4-L)
  have hx : 0 < 4-L := sub_pos.mpr hL4
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hx.le
  have ht1 : t ≤ 1 := (div_le_one hx).2 (by linarith only [hh])
  have hμ : (1-t)*L+t*4=μ := by dsimp [t]; field_simp [hx.ne']; ring
  have he := convexOn_exp.2 (Set.mem_univ (L*u/7)) (Set.mem_univ (4*u/7))
    (sub_nonneg.mpr ht1) ht (show 1-t+t=1 by ring)
  rw [smul_eq_mul,smul_eq_mul,show (1-t)*(L*u/7)+t*(4*u/7)=μ*u/7 by
    linear_combination u/7*hμ] at he
  have h1 : 0 < eightLayerRay L u-Real.exp (L*u/7) := sub_pos.mpr hL
  have h2 : 0 < eightLayerRay 4 u-Real.exp (4*u/7) := sub_pos.mpr h4
  have hpos : 0 < (1-t)*(eightLayerRay L u-Real.exp (L*u/7))+
      t*(eightLayerRay 4 u-Real.exp (4*u/7)) := by
    by_cases ht0 : t=0
    · simpa [ht0] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) h1.le) (mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) h2)
  have ha : (1-t)*eightLayerRay L u+t*eightLayerRay 4 u = eightLayerRay μ u := by
    rw [←hμ]; unfold eightLayerRay; ring
  change Real.exp (μ*u/7) < eightLayerRay μ u
  simp only [smul_eq_mul] at he
  nlinarith only [he,hpos,ha]

private theorem eight_layer_strict {μ : ℝ} (hl : (26125/8023:ℝ) ≤ μ) (hh : μ ≤ 4) :
    Real.exp (μ * (15811/10000) / 7) < eightLayerRay μ (15811/10000) := by
  exact eight_layer_interval_obstruction (by norm_num) hl hh
    (eight_layer_endpoint _ (Or.inl rfl)) (eight_layer_endpoint _ (Or.inr rfl))

/-- Uniform perfect-test means suffice, even when the law itself is biased.
The single test activity 15811/10000 forces mass strictly below 26125/8023. -/
theorem eight_constant_test_mass_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (h : ∀ F, IsUnorderedPartition F →
      (∑ i, w i * (1+15811/10000:ℝ)^((M i ∩ F).card)) ≤
        Real.exp ((∑ i, w i*((M i).card:ℝ))*(15811/10000)/7)) :
    (∑ i, w i * ((M i).card : ℝ)) < 26125/8023 := by
  let μ := ∑ i, w i * ((M i).card : ℝ)
  have hm : μ ≤ 4 := calc
    _ ≤ ∑ i, w i*(4:ℝ) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast block_rank_le (by decide : 0 < 2) (M i) (hM i)) (hw i)
    _ = _ := by rw [←Finset.sum_mul,hn,one_mul]
  have hh := eight_layer_ray_forced w M hw hn hM (15811/10000) (by norm_num) h
  by_contra! hbad
  exact (not_lt_of_ge hh) (eight_layer_strict hbad hm)


/-- On a uniform perfect matching retain all four edges with probability μ−3,
and otherwise erase the edge incident to a uniformly chosen vertex. -/
noncomputable def eightLayerWeight (μ : ℝ) (ω : EightRetainedSample) : ℝ :=
  rowWeight ω.1 * ω.2.elim (μ-3) (fun _ => (4-μ)/8)

private theorem layer_nonnegative {μ : ℝ} (h3 : 3 ≤ μ) (h4 : μ ≤ 4)
    (ω : EightRetainedSample) : 0 ≤ eightLayerWeight μ ω := by
  rcases ω with ⟨σ,_|v⟩
  · exact mul_nonneg (by unfold rowWeight; positivity) (sub_nonneg.mpr h3)
  · exact mul_nonneg (by unfold rowWeight; positivity) (div_nonneg (sub_nonneg.mpr h4) (by norm_num))

private noncomputable def fullRowWeight (ω : EightRetainedSample) : ℝ :=
  ω.2.elim (rowWeight ω.1) (fun _ => 0)

private theorem full_inclusion (T : Finset EightBlock) :
    inclusionMass fullRowWeight eightRetainedEdges T = inclusionMass rowWeight rowSample T := by
  classical
  unfold inclusionMass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_option]
  change (if T ⊆ rowSample σ then rowWeight σ else 0) +
    (∑ v : EightVertex, if T ⊆ eightRetainedEdges (σ,some v) then (0:ℝ) else 0) = _
  rw [Finset.sum_eq_zero (fun v _ => by split <;> rfl),add_zero]

private noncomputable def layerInclusion (μ : ℝ) (r : ℕ) : ℝ :=
  (1-(r:ℝ)*(4-μ)/4) / ∏ i ∈ Finset.range r, blockProfile 2 4 i

private theorem layer_inclusion (μ : ℝ) (T : Finset EightBlock) [Decidable (pairCompatible blockDisjoint T)] :
    inclusionMass (eightLayerWeight μ) eightRetainedEdges T =
    if pairCompatible blockDisjoint T then layerInclusion μ T.card else 0 := by
  classical
  let c := (160*μ-521)/119
  have he (ω : EightRetainedSample) : eightLayerWeight μ ω =
      c*fullRowWeight ω+(1-c)*eightRetainedWeight ω := by
    rcases ω with ⟨σ, _|v⟩ <;> simp [eightLayerWeight,fullRowWeight,eightRetainedWeight,Option.elim,c] <;> ring
  have hlin : inclusionMass (eightLayerWeight μ) eightRetainedEdges T =
      c*inclusionMass fullRowWeight eightRetainedEdges T +
        (1-c)*inclusionMass eightRetainedWeight eightRetainedEdges T := by
    unfold inclusionMass
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp [he]
  rw [hlin,full_inclusion,blocks_inclusionMass (by decide : 0 < 2) T,eightRetained_inclusion]
  split_ifs
  · simp [layerInclusion,retainedEightInclusion,blockProfile,c,div_eq_mul_inv]
    ring
  · ring

/-- Exact scalar characterization for the explicit adjacent-layer law. -/
theorem eight_layer_poisson_iff {μ : ℝ} (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (eightLayerWeight μ) eightRetainedEdges Finset.univ a ≤
        Real.exp ((μ/28)*∑ e, a e)) ↔
    ∀ t : ℝ, 0 ≤ t → eightLayerRay μ t ≤ Real.exp (μ*t/7) := by
  classical
  let K := rowSample (1 : EightTestPerm)
  have hk : K.card = 4 := unorderedPartition_card (by decide : 0 < 2) (rowSample_partition _)
  have hK : pairCompatible blockDisjoint K := rowSample_compatible _ _ le_rfl
  have hrow (t : ℝ) : transform (eightLayerWeight μ) eightRetainedEdges K (fun _ => t) =
      eightLayerRay μ t := by
    rw [transform_constant_on_disjoint _ _ K (layerInclusion μ) t (fun T hT => by
      rw [layer_inclusion,ite_eq_left (show pairCompatible blockDisjoint T from
        fun e he f hf h => hK e (hT he) f (hT hf) h)])]
    rw [hk]
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,layerInclusion,blockProfile,Nat.choose,eightLayerRay]
    ring
  have hh := benchmark_iff_maximum_ray (eightLayerWeight μ) eightRetainedEdges Finset.univ K blockDisjoint
    (fun T _ => Finset.sum_nonneg fun ω _ => by
      split <;> first | exact layer_nonnegative h3 h4 _ | exact le_rfl)
    (Finset.subset_univ _) hK (fun T _ hT => by rw [hk]; exact block_rank_le (by decide : 0 < 2) T hT)
    (layerInclusion μ) (fun T _ => layer_inclusion μ T) (fun x => Real.exp ((μ/28)*x))
  simp only [Finset.mem_univ,forall_const,hrow,hk,Nat.cast_ofNat] at hh
  simpa only [show ∀ t:ℝ, (μ/28)*(4*t)=μ*t/7 by intro t; ring] using hh

theorem eight_layer_parameters {μ : ℝ} (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∀ ω, 0 ≤ eightLayerWeight μ ω) ∧ (∑ ω, eightLayerWeight μ ω) = 1 ∧
    (∀ ω, pairCompatible blockDisjoint (eightRetainedEdges ω)) ∧
    (∀ e : Block 4 2, inclusionMass (eightLayerWeight μ) eightRetainedEdges {e} = μ/28) ∧
    (∑ ω, eightLayerWeight μ ω * ((eightRetainedEdges ω).card:ℝ)) = μ := by
  classical
  have hnorm : (∑ ω, eightLayerWeight μ ω) = 1 := by
    simpa [inclusionMass, pairCompatible, layerInclusion] using layer_inclusion μ ∅
  have hp (e : Block 4 2) : inclusionMass (eightLayerWeight μ) eightRetainedEdges {e} = μ/28 := by
    rw [layer_inclusion]
    norm_num [pairCompatible,layerInclusion,blockProfile]
    ring
  refine ⟨layer_nonnegative h3 h4,hnorm,eightRetained_matching,hp,?_⟩
  have h := eight_hit_sum_by_edges (eightLayerWeight μ) eightRetainedEdges Finset.univ
  simp only [Finset.inter_univ] at h
  rw [h]
  have hpe (e : Block 4 2) : (∑ ω, if e ∈ eightRetainedEdges ω then eightLayerWeight μ ω else 0) = μ/28 := by
    simpa [inclusionMass] using hp e
  simp only [hpe,Finset.sum_const,Finset.card_univ,eight_card_edges,nsmul_eq_mul]
  norm_num
  ring


/-- Integer coefficientwise minorant of the order-ten exponential residual,
after clearing 10¹³ and cancelling the double zero at the origin. -/
private noncomputable def layerResidual (t : ℝ) : ℝ :=
  5167258897 - 686605658*t - 4895240749*t^2 + 1815206605*t^3 + 140733106*t^4 + 9352327*t^5 + 543814*t^6 + 28108*t^7 + 1307*t^8

private theorem layerResidual_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ layerResidual t := by
  by_cases h : t ≤ 1
  · have hu := sub_nonneg.mpr h
    have hex : layerResidual t =
        5167258897*(1-t)^8 +
        40651465518*t^1*(1-t)^7 +
        134981768761*t^2*(1-t)^6 +
        247391541525*t^3*(1-t)^5 +
        273465079656*t^4*(1-t)^4 +
        186154836023*t^5*(1-t)^3 +
        75860984544*t^6*(1-t)^2 +
        16828525242*t^7*(1-t)^1 +
        1551277757*t^8 := by unfold layerResidual; ring
    rw [hex]
    positivity
  · let x := t-1
    have hx : 0 ≤ x := sub_nonneg.mpr (le_of_not_ge h)
    let z := x-581/1000
    have he : 4*4000000000*layerResidual (1+x) =
        (2*4000000000*z + (-172476125576233319340657973/125000000000000000000))^2 +
        (4375659466950242300259043724164858040032747371431531271/15625000000000000000000000000000000000000) +
        4*4000000000*z^2*((593120847308777647323245669/1000000000000000000) + (1363135918511631220348821/500000000000000)*x + (42595011457042317547/200000000000)*x^2 + (3555454082486887/250000000)*x^3 + (823300944681/1000000)*x^4 + (20041367/500)*x^5 + 1307*x^6) := by
      dsimp [layerResidual,z]
      ring
    have hpos : 0 ≤ 4*4000000000*layerResidual (1+x) := by rw [he]; positivity
    rw [show 1+x=t by dsimp [x]; ring] at hpos
    linarith only [hpos]

/-- The two-region polynomial certificate at mass 10788/3313. -/
theorem eight_improved_layer_ray (t : ℝ) (ht : 0 ≤ t) :
    eightLayerRay (10788/3313) t ≤ Real.exp ((10788/3313)*t/7) := by
  have h := Real.sum_le_exp_of_nonneg (n:=11) (show 0 ≤ (10788/3313:ℝ)*t/7 by positivity)
  apply le_trans _ h
  have hp := mul_nonneg (sq_nonneg t) (layerResidual_nonneg t ht)
  have hm : 0 ≤ (∑ j ∈ Finset.range 11, (((10788/3313:ℝ)*t/7)^j/(j.factorial:ℝ)))
      - eightLayerRay (10788/3313) t - t^2*layerResidual t/10000000000000 := by
    norm_num [Finset.sum_range_succ,Nat.factorial,eightLayerRay,layerResidual]
    apply sub_nonneg.mp
    ring_nf
    positivity
  linarith only [hp,hm]

/-- The same explicitly defined law realizes all 28 marginals, has mass
10788/3313, and satisfies the positive transform simultaneously for all activities. -/
theorem eight_improved_layer_law :
    ∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ σ, w (σ,none) = rowWeight σ * (849/3313) ∧ M (σ,none) = rowSample σ) ∧
      (∀ σ v, w (σ,some v) = rowWeight σ * ((4-10788/3313)/8) ∧
        M (σ,some v) = (rowSample σ).filter (fun e => v ∉ e.val)) ∧
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e} = (10788/3313)/28 ∧ inclusionMass w M {e} ≤ 1/7) ∧
      (∑ ω, w ω*((M ω).card:ℝ)) = 10788/3313 ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp (((10788/3313)/28)*∑ e, a e)) := by
  obtain ⟨hw,hn,hM,hp,hm⟩ := eight_layer_parameters (μ:=10788/3313) (by norm_num) (by norm_num)
  refine ⟨eightLayerWeight (10788/3313),eightRetainedEdges,?_,?_,hw,hn,hM,
    fun e => ⟨hp e,by rw [hp]; norm_num⟩,hm,
    (eight_layer_poisson_iff (μ:=10788/3313) (by norm_num) (by norm_num)).2 eight_improved_layer_ray⟩
  · intro σ
    refine ⟨?_,rfl⟩
    change rowWeight σ * (10788 / 3313 - 3) = _
    norm_num
  · intro σ v
    exact ⟨rfl,by classical exact Finset.filter_congr fun _ _ => Iff.rfl⟩


/-- Reduction of all fixed perfect tests for any input law of this mass
to the full vector comparison for a canonical, label-invariant realization. -/
theorem eight_layer_replacement {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i=1)
    (hM : ∀ i, pairCompatible blockDisjoint (M i))
    (h3 : 3 ≤ ∑ i, w i*((M i).card:ℝ))
    (h : ∀ u : ℝ, 0 ≤ u → ∀ F, IsUnorderedPartition F →
      (∑ i, w i*(1+u)^((M i ∩ F).card)) ≤ Real.exp ((∑ i, w i*((M i).card:ℝ))*u/7)) :
    let μ := ∑ i, w i*((M i).card:ℝ)
    ∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (eightLayerWeight μ) eightRetainedEdges Finset.univ a ≤
        Real.exp ((μ/28)*∑ e, a e) := by
  dsimp only
  have hm : (∑ i, w i*((M i).card:ℝ)) ≤ 4 := calc
    _ ≤ ∑ i, w i*(4:ℝ) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast block_rank_le (by decide : 0 < 2) (M i) (hM i)) (hw i)
    _ = _ := by rw [← Finset.sum_mul,hn,one_mul]
  exact (eight_layer_poisson_iff h3 hm).2 (fun u hu => eight_layer_ray_forced w M hw hn hM u hu (h u hu))

private theorem indicator_perfect_test {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset (Block 4 2)) (F : Finset (Block 4 2)) (t : ℝ) :
    transform w M Finset.univ (fun e => if e ∈ F then t else 0) =
      ∑ ω, w ω*(1+t)^((M ω ∩ F).card) := by
  classical
  unfold transform
  refine Finset.sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
  calc
    _ = ∏ e : Block 4 2, if e ∈ M ω ∩ F then (1+t) else 1 := by
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hm : e ∈ M ω <;> by_cases hf : e ∈ F <;> simp [hm,hf]
    _ = _ := by
      rw [←Finset.prod_filter]
      have hf : (Finset.univ.filter (fun e => e ∈ M ω ∩ F)) = M ω ∩ F := by ext; simp
      rw [hf,Finset.prod_const]

/-- Feasibility for common marginals μ/28 on eight labels is determined
by one quartic inequality on the nonnegative half-line, at every mass in [3,4].
The sample type on the left suffices whenever any finite sample type suffices. -/
theorem eight_uniform_mass_criterion (μ : ℝ) (h3 : 3 ≤ μ) (h4 : μ ≤ 4) :
    (∃ (w : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → ℝ)
      (M : (Equiv.Perm (Fin 4 × Fin 2) × Option (Fin 4 × Fin 2)) → Finset (Block 4 2)),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω)=1 ∧ (∀ ω, pairCompatible blockDisjoint (M ω)) ∧
      (∀ e : Block 4 2, inclusionMass w M {e}=μ/28) ∧ (∑ ω, w ω*((M ω).card:ℝ))=μ ∧
      (∀ a : Block 4 2 → ℝ, (∀ e, 0 ≤ a e) →
        transform w M Finset.univ a ≤ Real.exp ((μ/28)*∑ e, a e))) ↔
    ∀ u : ℝ, 0 ≤ u → 1+μ*u/7+(3*μ-6)*u^2/35+(3*μ-8)*u^3/105+(μ-3)*u^4/105 ≤ Real.exp (μ*u/7) := by
  classical
  constructor
  · rintro ⟨w,M,hw,hn,hM,_,hm,hP⟩ u hu
    change eightLayerRay μ u ≤ Real.exp (μ*u/7)
    rw [←hm]
    apply eight_layer_ray_forced w M hw hn hM u hu
    intro F hF
    have ht := hP (fun e => if e ∈ F then u else 0) (fun e => by split <;> first | exact hu | exact le_rfl)
    have hc : F.card=4 := unorderedPartition_card (by decide : 0 < 2) hF
    have hsum : (∑ e : Block 4 2, if e ∈ F then u else 0) = 4*u := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun e => e ∈ F) = F := by ext; simp
      rw [hf,Finset.sum_const,hc,nsmul_eq_mul]
      norm_num
    rw [indicator_perfect_test,hsum,show (μ/28)*(4*u)=μ*u/7 by ring] at ht
    simpa only [hm] using ht
  · intro h
    obtain ⟨hw,hn,hM,hp,hm⟩ := eight_layer_parameters h3 h4
    exact ⟨_,_,hw,hn,hM,hp,hm,(eight_layer_poisson_iff h3 h4).2 h⟩

end PoissonRoute
