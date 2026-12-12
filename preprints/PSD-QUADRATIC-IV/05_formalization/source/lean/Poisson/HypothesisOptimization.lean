module
public import Poisson.LawCriterion

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

private theorem transform_activity_congr {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (H : Finset E) {a b : E → ℝ}
    (hab : ∀ e ∈ H, a e = b e) : transform w M H a = transform w M H b := by
  unfold transform
  refine Finset.sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
  exact Finset.prod_congr rfl fun e he => by rw [hab e he]

/-- For every scalar benchmark, it suffices to test constant activity on one
largest compatible family. Joint inclusions only have to depend on cardinality
for compatible families and vanish for incompatible ones. The benchmark is an
arbitrary real function, and the result includes rank zero. -/
theorem benchmark_iff_maximum_ray {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E)
    (H K : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hmass : ∀ T ⊆ H, 0 ≤ inclusionMass w M T)
    (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card)
    (α : ℕ → ℝ)
    (hinc : ∀ T ⊆ H, inclusionMass w M T = if pairCompatible R T then α T.card else 0)
    (F : ℝ → ℝ) :
    (∀ a : E → ℝ, (∀ e ∈ H, 0 ≤ a e) → transform w M H a ≤ F (∑ e ∈ H, a e)) ↔
      ∀ t : ℝ, 0 ≤ t → transform w M K (fun _ => t) ≤ F ((K.card : ℝ) * t) := by
  classical
  constructor
  · intro h t ht
    let a : E → ℝ := fun e => if e ∈ K then t else 0
    have ha (e : E) : 0 ≤ a e := by by_cases he : e ∈ K <;> simp [a,he,ht]
    have hz : transform w M H a = transform w M K (fun _ => t) :=
      (transform_restrict_zero w M hKH a (fun e _ he => by simp [a,he])).trans
        (transform_activity_congr w M K (fun e he => by simp [a,he]))
    have hsum : (∑ e ∈ H, a e) = (K.card : ℝ)*t := by
      calc
        _ = ∑ e ∈ K, a e := (Finset.sum_subset hKH (fun e _ he => by simp [a,he])).symm
        _ = ∑ _e ∈ K, t := Finset.sum_congr rfl fun e he => by simp [a,he]
        _ = _ := by simp [nsmul_eq_mul]
    simpa only [hz,hsum] using h a (fun e _ => ha e)
  · intro h a ha
    by_cases hk0 : K.card = 0
    · have hH : H = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have hc : pairCompatible R {e} := by simp [pairCompatible]
        have hle := hrank {e} (Finset.singleton_subset_iff.mpr he) hc
        simp [hk0] at hle
      simpa [hH,Finset.card_eq_zero.mp hk0,transform] using h 0 le_rfl
    let b : E → ℝ := fun e => if e ∈ H then a e else 0
    have hb (e : E) : 0 ≤ b e := by
      by_cases he : e ∈ H <;> simp [b,he,ha e]
    have hbH (e : E) (he : e ∈ H) : b e = a e := by simp [b,he]
    have hsum : (∑ e ∈ H, b e) = ∑ e ∈ H, a e := Finset.sum_congr rfl hbH
    let c : ℕ → ℝ := fun r => max (α r) 0
    have hinc' (T : Finset E) (hT : T ⊆ H) :
        inclusionMass w M T = if pairCompatible R T then c T.card else 0 := by
      rw [hinc T hT]
      split_ifs with hc
      · have hv := hmass T hT
        simp only [hinc T hT, ite_eq_left hc] at hv
        exact (max_eq_left hv).symm
      · rfl
    let t := (∑ e ∈ H, a e) / (K.card : ℝ)
    have hk : (0:ℝ) < K.card := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have ht : 0 ≤ t := div_nonneg (Finset.sum_nonneg ha) hk.le
    have hKt : (K.card:ℝ)*t = ∑ e ∈ H, a e := by dsimp [t]; field_simp
    have henv := transform_le_envelope w M H R K.card hrank b hb c
      (fun _ => le_max_right _ _) hinc'
    rw [transform_activity_congr w M H hbH,hsum] at henv
    have hrow := transform_constant_on_disjoint w M K c t (fun T hT => by
      have hc : pairCompatible R T := fun i hi j hj hn => hK i (hT hi) j (hT hj) hn
      rw [hinc' T (hT.trans hKH), ite_eq_left hc])
    apply henv.trans
    calc
      _ = ∑ r ∈ Finset.range (K.card+1), c r * ((K.card.choose r:ℝ)*t^r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.card_le_card hKH; omega)) ?_
        intro r _ hr
        have hgt : K.card < r := by simp only [Finset.mem_range] at hr; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      _ = transform w M K (fun _ => t) := by
        rw [hrow]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ _ := by simpa only [hKt] using h t ht


private theorem profile_congr_prefix (B C : ℕ → ℝ) (s : ℕ) (t : ℝ)
    (h : ∀ i < s, B i = C i) : profilePolynomial B s t = profilePolynomial C s t := by
  apply Finset.sum_congr rfl
  intro r hr
  have heq : (∏ i ∈ Finset.range r, B i) = ∏ i ∈ Finset.range r, C i :=
    Finset.prod_congr rfl fun i hi => h i (by
      have := Finset.mem_range.mp hr
      have := Finset.mem_range.mp hi
      omega)
  rw [heq]

/-- The second-order threshold only needs cumulative losses from the first
exposure, and positivity is required solely on the active denominator prefix.
Ranks zero and one satisfy every positive Poisson test automatically. -/
theorem profile_poisson_iff_secants (B : ℕ → ℝ) (s : ℕ)
    (hpos : ∀ i < s, 0 < B i)
    (hsec : ∀ i, 2 ≤ i → i < s → B 0 - B i ≤ (i:ℝ)*(B 0 - B 1)) :
    (∀ t : ℝ, 0 ≤ t → profilePolynomial B s t ≤ Real.exp (((s:ℝ)/B 0)*t)) ↔
      s ≤ 1 ∨ ((s:ℝ)-1)*B 0 ≤ (s:ℝ)*B 1 := by
  by_cases hs : s ≤ 1
  · simp only [hs, true_or, iff_true]
    intro t ht
    interval_cases s
    · simp [profilePolynomial]
    · have he := Real.add_one_le_exp (1/B 0*t)
      convert he using 1
      · norm_num [profilePolynomial,Finset.sum_range_succ,Finset.prod_range_succ]
        ring
      · norm_num
  have hs2 : 2 ≤ s := by omega
  have hsR : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hb₀ := hpos 0 (by omega)
  have hb₁ := hpos 1 (by omega)
  simp only [hs, false_or]
  constructor
  · intro h
    let C : ℕ → ℝ := fun i => max (B i) 0
    have hpre (i : ℕ) (hi : i < s) : C i = B i := max_eq_left (hpos i hi).le
    have hlow (t : ℝ) (ht : 0 < t) :
        1 + ((s:ℝ)/B 0)*t + ((s.choose 2 : ℝ)/(B 0*B 1))*t^2 ≤ profilePolynomial B s t := by
      simpa only [hpre 0 (by omega), hpre 1 (by omega), profile_congr_prefix C B s t hpre] using
        (profilePolynomial_quadratic_lower (B:=C) hs2 (fun i => le_max_right _ _) ht.le)
    have hc := second_coefficient_necessary _ _ _ (div_nonneg hsR.le hb₀.le) hlow
      (fun t ht => h t ht.le)
    rw [div_pow, div_div] at hc
    have hquad := (div_le_div_iff₀ (mul_pos hb₀ hb₁)
      (mul_pos (pow_pos hb₀ 2) (by norm_num : (0:ℝ) < 2))).mp hc
    rw [Nat.cast_choose_two] at hquad
    apply le_of_mul_le_mul_left _ (mul_pos hsR hb₀)
    nlinarith only [hquad]
  · intro hc t ht
    apply profilePolynomial_upper hb₀ hpos ht
    intro r hr
    apply Finset.prod_le_prod₀
    · intro i hi
      have his : (i:ℝ) ≤ s := by
        exact_mod_cast (le_trans (Finset.mem_range.mp hi).le hr)
      exact mul_nonneg (sub_nonneg.mpr his) hb₀.le
    · intro i hi
      have his : i < s := (Finset.mem_range.mp hi).trans_le hr
      have hd : B 0 - B i ≤ (i:ℝ)*(B 0-B 1) := by
        by_cases hi2 : 2 ≤ i
        · exact hsec i hi2 his
        · interval_cases i <;> simp
      have h1 := mul_le_mul_of_nonneg_left hd hsR.le
      have h2 := mul_le_mul_of_nonneg_left
        (show (s:ℝ)*(B 0-B 1) ≤ B 0 by linarith only [hc]) (show (0:ℝ) ≤ i by positivity)
      nlinarith only [h1,h2]


/-- Finite-law version of the sharp second-order threshold under cumulative
secant control. All sign assumptions concern denominators that actually occur.
The activities themselves only need to be nonnegative on the marked family. -/
theorem finite_law_poisson_iff_secants {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E)
    (H K : Finset E) (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card)
    (B : ℕ → ℝ) (hpos : ∀ i < K.card, 0 < B i)
    (hsec : ∀ i, 2 ≤ i → i < K.card → B 0 - B i ≤ (i:ℝ)*(B 0 - B 1))
    (hinc : ∀ T ⊆ H, inclusionMass w M T =
      if pairCompatible R T then 1 / ∏ i ∈ Finset.range T.card, B i else 0) :
    (∀ a : E → ℝ, (∀ e ∈ H, 0 ≤ a e) →
      transform w M H a ≤ Real.exp ((1/B 0)*(∑ e ∈ H, a e))) ↔
      K.card ≤ 1 ∨ ((K.card:ℝ)-1)*B 0 ≤ (K.card:ℝ)*B 1 := by
  classical
  let α := fun r : ℕ => 1 / ∏ i ∈ Finset.range r, B i
  have hmass (T : Finset E) (hTH : T ⊆ H) : 0 ≤ inclusionMass w M T := by
    rw [hinc T hTH]
    split_ifs with hT
    · refine div_nonneg zero_le_one (Finset.prod_nonneg fun i hi => ?_)
      exact (hpos i ((Finset.mem_range.mp hi).trans_le (hrank T hTH hT))).le
    · exact le_rfl
  have hrow (t : ℝ) : transform w M K (fun _ => t) = profilePolynomial B K.card t := by
    rw [transform_constant_on_disjoint w M K α t (fun T hT => by
      have hc : pairCompatible R T := fun i hi j hj hn => hK i (hT hi) j (hT hj) hn
      rw [hinc T (hT.trans hKH), ite_eq_left hc])]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [α]
    ring
  rw [benchmark_iff_maximum_ray w M H K R hmass hKH hK hrank α hinc
    (fun x => Real.exp ((1/B 0)*x))]
  have heq (t : ℝ) : (1/B 0)*((K.card:ℝ)*t) = ((K.card:ℝ)/B 0)*t := by ring
  simp_rw [hrow,heq]
  exact profile_poisson_iff_secants B K.card hpos hsec

end PoissonRoute
