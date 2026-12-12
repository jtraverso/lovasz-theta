module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace PoissonMatching

section FiniteLaw

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

/-- Joint inclusion mass of a prescribed family, under an explicitly weighted finite sample. -/
noncomputable def inclusionMass (w : Ω → ℝ) (M : Ω → Finset E) (T : Finset E) : ℝ :=
  ∑ u, if T ⊆ M u then w u else 0

/-- The positive-activity transform restricted to the observed family H. -/
noncomputable def transform (w : Ω → ℝ) (M : Ω → Finset E)
    (H : Finset E) (a : E → ℝ) : ℝ :=
  ∑ u, w u * ∏ e ∈ H, (1 + if e ∈ M u then a e else 0)

private theorem masked_monomial (T M : Finset E) (a : E → ℝ) :
    (∏ e ∈ T, (if e ∈ M then a e else 0)) = if T ⊆ M then ∏ e ∈ T, a e else 0 := by
  classical
  by_cases h : T ⊆ M
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun e he => ite_eq_left (h he)
  · rw [ite_eq_right h]
    obtain ⟨e, heT, heM⟩ : ∃ e ∈ T, e ∉ M := by
      by_contra! h'
      exact h (fun _ he => h' _ he)
    exact Finset.prod_eq_zero heT (ite_eq_right heM)

/-- Subset expansion for every finite law. Normalization is unnecessary for this identity. -/
theorem transform_expansion (w : Ω → ℝ) (M : Ω → Finset E)
    (H : Finset E) (a : E → ℝ) :
    transform w M H a = ∑ T ∈ H.powerset, inclusionMass w M T * ∏ e ∈ T, a e := by
  classical
  unfold transform
  simp_rw [Finset.prod_one_add, Finset.mul_sum, masked_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold inclusionMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : T ⊆ M u <;> simp [h]

/-- Total activity monomial of compatible marked families of a given size. -/
noncomputable def compatibleWeight (H : Finset E) (D : Finset E → Prop)
    [DecidablePred D] (a : E → ℝ) (r : ℕ) : ℝ :=
  ∑ T ∈ H.powersetCard r, if D T then ∏ e ∈ T, a e else 0

omit [DecidableEq E] in
private theorem sum_powerset_levels (H : Finset E) (f : Finset E → ℝ) :
    (∑ T ∈ H.powerset, f T) = ∑ r ∈ Finset.range (H.card+1), ∑ T ∈ H.powersetCard r, f T := by
  classical
  simp_rw [Finset.powersetCard_eq_filter]
  symm
  exact Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_card (Finset.mem_powerset.mp hT)))) f

/-- Group the true joint inclusion masses by cardinality, omitting incompatible sets. -/
theorem transform_by_rank (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E)
    (a : E → ℝ) (D : Finset E → Prop) [DecidablePred D] (α : ℕ → ℝ)
    (hα : ∀ T ⊆ H, inclusionMass w M T = if D T then α T.card else 0) :
    transform w M H a =
      ∑ r ∈ Finset.range (H.card + 1), α r * compatibleWeight H D a r := by
  classical
  rw [transform_expansion, sum_powerset_levels]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold compatibleWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨hTH, hcard⟩ := Finset.mem_powersetCard.mp hT
  rw [hα T hTH, hcard]
  by_cases h : D T <;> simp [h]

/-- For a compatible clique of marked objects, constant activities realize the exact
rank polynomial. This is the lower (attainment) side of the envelope. -/
theorem transform_constant_on_disjoint (w : Ω → ℝ) (M : Ω → Finset E)
    (K : Finset E) (α : ℕ → ℝ) (u : ℝ)
    (hα : ∀ T ⊆ K, inclusionMass w M T = α T.card) :
    transform w M K (fun _ => u) =
      ∑ r ∈ Finset.range (K.card + 1), (K.card.choose r : ℝ) * (α r * u ^ r) := by
  classical
  rw [transform_expansion, sum_powerset_levels]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _T ∈ K.powersetCard r, α r * u ^ r := by
      refine Finset.sum_congr rfl fun T hT => ?_
      obtain ⟨hTK, hcard⟩ := Finset.mem_powersetCard.mp hT
      simp [hα T hTK, hcard]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Off-support zero activities do not affect the transform. -/
theorem transform_restrict_zero (w : Ω → ℝ) (M : Ω → Finset E)
    {K H : Finset E} (hKH : K ⊆ H) (a : E → ℝ)
    (hz : ∀ e ∈ H, e ∉ K → a e = 0) :
    transform w M H a = transform w M K a := by
  classical
  unfold transform
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact (Finset.prod_subset hKH fun e he hK => by simp [hz e he hK]).symm

end FiniteLaw

section ElementarySymmetric

variable {E : Type*} [DecidableEq E]

/-- The elementary symmetric polynomial on the coordinates supported on H. -/
noncomputable def elementaryWeight (H : Finset E) (a : E → ℝ) (r : ℕ) : ℝ :=
  ∑ T ∈ H.powersetCard r, ∏ e ∈ T, a e

private theorem elementary_insert (H : Finset E) {x : E} (hx : x ∉ H)
    (a : E → ℝ) (r : ℕ) :
    elementaryWeight (insert x H) a (r+1) =
      elementaryWeight H a (r+1) + a x * elementaryWeight H a r := by
  classical
  unfold elementaryWeight
  rw [Finset.powersetCard_succ_insert hx]
  have hn : ∀ T ∈ H.powersetCard r, x ∉ T :=
    fun T hT h => hx ((Finset.mem_powersetCard.mp hT).1 h)
  have hd : Disjoint (H.powersetCard (r+1)) ((H.powersetCard r).image (insert x)) := by
    refine Finset.disjoint_left.mpr ?_
    intro T hT hI
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hI
    exact hx ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self ..))
  have hinj : Set.InjOn (insert x) (↑(H.powersetCard r) : Set (Finset E)) := by
    intro T hT U hU heq
    have := congrArg (fun S : Finset E => S.erase x) heq
    simpa [hn T hT, hn U hU] using this
  rw [Finset.sum_union hd, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun T hT => Finset.prod_insert (hn T hT)

/-- Tangent-line induction for the elementary symmetric mean. -/
private theorem symmetric_mean_step (n r : ℕ) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    (n.choose (r+1) : ℝ) * u^(r+1) + a * (n.choose r : ℝ) * u^r ≤
      ((n+1).choose (r+1) : ℝ) * ((a+(n:ℝ)*u)/((n:ℝ)+1))^(r+1) := by
  let v := (a + (n:ℝ) * u) / ((n:ℝ) + 1)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hmean : ((n:ℝ)+1)*(v-u) = a-u := by
    dsimp [v]
    field_simp
    ring
  have hb : ((n+1).choose (r+1) : ℝ) * ((r:ℝ)+1) =
      ((n:ℝ)+1) * (n.choose r : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n r).symm
  have hs : ((n+1).choose (r+1) : ℝ) =
      (n.choose r : ℝ) + (n.choose (r+1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ' n r
  have hc : ((n+1).choose (r+1) : ℝ) * ((r:ℝ)+1) * (v-u) =
      (n.choose r : ℝ)*(a-u) := by
    rw [hb, ← hmean]
    ring
  have htan := pow_add_mul_le_add_pow (a := u) (b := v-u) hu (by linarith : 0 ≤ 2*u+(v-u)) (r+1)
  have hadd : u + (v-u) = v := by ring
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hadd] at htan
  change _ ≤ ((n+1).choose (r+1) : ℝ) * v^(r+1)
  calc
    _ = ((n+1).choose (r+1) : ℝ) * u^(r+1) +
        u^r * ((n.choose r : ℝ)*(a-u)) := by rw [hs, pow_succ]; ring
    _ = ((n+1).choose (r+1) : ℝ) *
        (u^(r+1) + ((r:ℝ)+1)*u^r*(v-u)) := by rw [← hc]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact htan

/-- Maclaurin's upper bound by the first mean on a clique, allowing unused
coordinates with activity zero in a prescribed size s. -/
theorem elementaryWeight_le (H : Finset E) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e)
    (s : ℕ) (hs : H.card ≤ s) (r : ℕ) :
    elementaryWeight H a r ≤ (s.choose r : ℝ) * ((∑ e ∈ H, a e)/(s:ℝ))^r := by
  classical
  induction H using Finset.induction_on generalizing s r with
  | empty =>
    cases r with
    | zero => simp [elementaryWeight, Finset.powersetCard_zero]
    | succ r =>
      have hz : (∅ : Finset E).powersetCard (r+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [elementaryWeight, hz]
  | @insert x H hx ih =>
    cases s with
    | zero => simp [Finset.card_insert_of_notMem hx] at hs
    | succ n =>
      have hH : H.card ≤ n := by simpa [Finset.card_insert_of_notMem hx] using hs
      let u : ℝ := (∑ e ∈ H, a e) / (n:ℝ)
      have hu : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun e _ => ha e) (by positivity)
      have hsum : (n:ℝ) * u = ∑ e ∈ H, a e := by
        by_cases hn : n = 0
        · subst n
          have he : H = ∅ := Finset.card_eq_zero.mp (by omega)
          simp [he]
        · dsimp [u]
          have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          field_simp [hn']
      cases r with
      | zero => simp [elementaryWeight, Finset.powersetCard_zero]
      | succ r =>
        rw [elementary_insert H hx, Finset.sum_insert hx]
        push_cast
        calc
          _ ≤ (n.choose (r+1) : ℝ) * u^(r+1) + a x * ((n.choose r : ℝ) * u^r) :=
            add_le_add (ih n hH (r+1)) (mul_le_mul_of_nonneg_left (ih n hH r) (ha x))
          _ = (n.choose (r+1) : ℝ) * u^(r+1) + a x * (n.choose r : ℝ) * u^r := by ring
          _ ≤ _ := by
            simpa only [hsum] using symmetric_mean_step n r hu (ha x)

end ElementarySymmetric

section GraphEnvelope

variable {E : Type*} [DecidableEq E]

/-- An admissible family is pairwise compatible (each ordered pair of distinct members). -/
def pairCompatible (R : E → E → Prop) (T : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j

private def merge (a : E → ℝ) (i j e : E) : ℝ :=
  if e = i then a i + a j else if e = j then 0 else a e

private theorem merge_nonneg (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (i j e : E) :
    0 ≤ merge a i j e := by
  simp only [merge]
  split_ifs <;> first | exact add_nonneg (ha _) (ha _) | exact le_rfl | exact ha _

private theorem sum_merge_erase (H : Finset E) (a : E → ℝ) {i j : E}
    (hi : i ∈ H) (hj : j ∈ H) (hne : i ≠ j) :
    ∑ e ∈ H.erase j, merge a i j e = ∑ e ∈ H, a e := by
  classical
  have hi' : i ∈ H.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  calc
    _ = ∑ e ∈ H.erase j, (a e + if e = i then a j else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have h : e ≠ j := (Finset.mem_erase.mp he).1
      by_cases h' : e = i <;> simp [merge, h, h']
    _ = (∑ e ∈ H.erase j, a e) + a j := by simp [Finset.sum_add_distrib, hi']
    _ = _ := Finset.sum_erase_add H a hj

private theorem merged_monomials (a : E → ℝ) (T : Finset E) {i j : E}
    (hne : i ≠ j) (h : ¬(i ∈ T ∧ j ∈ T)) :
    (a i + a j) * (∏ e ∈ T, a e) =
      a i * (∏ e ∈ T, merge a i j e) + a j * (∏ e ∈ T, merge a j i e) := by
  classical
  have aux (x y : E) (hx : x ∈ T) (hy : y ∉ T) :
      (∏ e ∈ T, merge a x y e) = (a x + a y) * ∏ e ∈ T.erase x, a e := by
    rw [← Finset.mul_prod_erase T (merge a x y) hx]
    congr 1
    · simp [merge]
    · refine Finset.prod_congr rfl fun e he => ?_
      have he₁ := (Finset.mem_erase.mp he).1
      have he₂ : e ≠ y := fun heq => hy (heq ▸ (Finset.mem_erase.mp he).2)
      simp [merge, he₁, he₂]
  by_cases hi : i ∈ T
  · have hj : j ∉ T := fun hj => h ⟨hi,hj⟩
    rw [aux i j hi hj, Finset.prod_eq_zero hi (show merge a j i i = 0 by simp [merge, hne]),
      ← Finset.mul_prod_erase T a hi]
    ring
  by_cases hj : j ∈ T
  · rw [aux j i hj hi,
      Finset.prod_eq_zero hj (show merge a i j j = 0 by simp [merge, hne.symm]),
      ← Finset.mul_prod_erase T a hj]
    ring
  have hu (x y : E) (hx : x ∉ T) (hy : y ∉ T) :
      (∏ e ∈ T, merge a x y e) = ∏ e ∈ T, a e := by
    refine Finset.prod_congr rfl fun e he => ?_
    have h₁ : e ≠ x := fun h => hx (h ▸ he)
    have h₂ : e ≠ y := fun h => hy (h ▸ he)
    simp [merge,h₁,h₂]
  rw [hu i j hi hj, hu j i hj hi]
  ring

private theorem weight_erase_zero (D : Finset E → Prop) [DecidablePred D] (a : E → ℝ)
    (H : Finset E) (r : ℕ) {j : E} (hz : a j = 0) :
    compatibleWeight H D a r = compatibleWeight (H.erase j) D a r := by
  classical
  unfold compatibleWeight
  symm
  refine Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset j H)) ?_
  intro T hT hT'
  have hjT : j ∈ T := by
    by_contra h
    apply hT'
    obtain ⟨hTH, hc⟩ := Finset.mem_powersetCard.mp hT
    exact Finset.mem_powersetCard.mpr ⟨fun e he =>
      Finset.mem_erase.mpr ⟨fun h' => h (h' ▸ he), hTH he⟩, hc⟩
  simp [Finset.prod_eq_zero hjT hz]

private theorem compress_identity (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (H : Finset E) (a : E → ℝ) (r : ℕ) {i j : E} (hne : i ≠ j) (hR : ¬ R i j) :
    (a i + a j) * compatibleWeight H (pairCompatible R) a r =
      a i * compatibleWeight (H.erase j) (pairCompatible R) (merge a i j) r +
      a j * compatibleWeight (H.erase i) (pairCompatible R) (merge a j i) r := by
  classical
  rw [← weight_erase_zero (pairCompatible R) (merge a i j) H r
      (show merge a i j j = 0 by simp [merge,hne.symm]),
    ← weight_erase_zero (pairCompatible R) (merge a j i) H r
      (show merge a j i i = 0 by simp [merge,hne])]
  unfold compatibleWeight
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : pairCompatible R T
  · simp only [ite_eq_left h]
    exact merged_monomials a T hne (fun ⟨hi,hj⟩ => hR (h i hi j hj hne))
  · simp [h]

/-- Weighted clique bound for every order, proven by nonedge compression followed
by the elementary symmetric-mean bound. The rank s may be any upper bound. -/
theorem weighted_clique_bound (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (H : Finset E) (s r : ℕ) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    compatibleWeight H (pairCompatible R) a r ≤
      (s.choose r : ℝ) * ((∑ e ∈ H, a e)/(s:ℝ))^r := by
  classical
  induction H using Finset.strongInductionOn generalizing a with
  | _ H ih =>
    by_cases hC : pairCompatible R H
    · apply le_trans _ (elementaryWeight_le H a ha s (hrank H (fun _ h => h) hC) r)
      unfold compatibleWeight elementaryWeight
      refine Finset.sum_le_sum fun T _ => ?_
      by_cases h : pairCompatible R T
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact Finset.prod_nonneg (fun e _ => ha e)
    · unfold pairCompatible at hC
      push Not at hC
      obtain ⟨i,hi,j,hj,hne,hR⟩ := hC
      by_cases h0 : a i + a j = 0
      · have hzi : a i = 0 := by linarith [ha i, ha j]
        rw [weight_erase_zero _ a H r hzi]
        have hsum := Finset.sum_erase_add H a hi
        rw [hzi, add_zero] at hsum
        rw [← hsum]
        exact ih (H.erase i) (Finset.erase_ssubset hi)
          (fun T hT => hrank T (hT.trans (Finset.erase_subset i H))) a ha
      · have hp : 0 < a i + a j := lt_of_le_of_ne (add_nonneg (ha i) (ha j)) (Ne.symm h0)
        have hjub := ih (H.erase j) (Finset.erase_ssubset hj)
          (fun T hT => hrank T (hT.trans (Finset.erase_subset j H)))
          (merge a i j) (merge_nonneg a ha i j)
        have hiub := ih (H.erase i) (Finset.erase_ssubset hi)
          (fun T hT => hrank T (hT.trans (Finset.erase_subset i H)))
          (merge a j i) (merge_nonneg a ha j i)
        rw [sum_merge_erase H a hi hj hne] at hjub
        rw [sum_merge_erase H a hj hi hne.symm] at hiub
        apply le_of_mul_le_mul_left _ hp
        rw [compress_identity R H a r hne hR, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hjub (ha i))
          (mul_le_mul_of_nonneg_left hiub (ha j))

/-- Finite-law upper envelope. The probability hypothesis only specifies inclusion
masses; all weighted graph inequalities are proved internally. -/
theorem transform_le_envelope {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (M : Ω → Finset E)
    (H : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (s : ℕ) (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ s)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (α : ℕ → ℝ) (hpos : ∀ r, 0 ≤ α r)
    (hlaw : ∀ T ⊆ H, inclusionMass w M T =
      if pairCompatible R T then α T.card else 0) :
    transform w M H a ≤ ∑ r ∈ Finset.range (H.card+1),
      α r * ((s.choose r : ℝ) * ((∑ e ∈ H, a e)/(s:ℝ))^r) := by
  rw [transform_by_rank w M H a _ α hlaw]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (weighted_clique_bound R H s r hrank a ha) (hpos r)

end GraphEnvelope

end PoissonMatching
