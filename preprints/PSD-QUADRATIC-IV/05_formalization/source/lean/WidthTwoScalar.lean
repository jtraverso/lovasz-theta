import CappedPowerSupport
import RetentionCertificates

/-! # The width-two scalar bound reduced to square budgets

The square input below is a four-coordinate inequality. The proof extends
it to arbitrary width using the already proved convex support reduction.
It is later supplied from the actual square's retention constant.
-/

open scoped BigOperators

namespace UnifiedPSD.WidthTwoScalar

open CappedTwoSupport CappedPowerSupport RetentionCertificates

noncomputable section

def squareSlack (t p x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  1 - (t * x₀ ^ p + t * x₁ ^ p) - (t * y₀ ^ p + t * y₁ ^ p) +
    2 * ((t * x₀ ^ p) * (t * y₁ ^ p) + (t * x₁ ^ p) * (t * y₀ ^ p))

def SquareBudgetBound (t p : ℝ) : Prop :=
  ∀ x₀ x₁ y₀ y₁ : ℝ, 0 ≤ x₀ → 0 ≤ x₁ → 0 ≤ y₀ → 0 ≤ y₁ →
    x₀ + x₁ ≤ 1 → y₀ + y₁ ≤ 1 → x₀ + y₀ ≤ 1 → x₁ + y₁ ≤ 1 →
    0 ≤ squareSlack t p x₀ x₁ y₀ y₁

theorem affine_nonneg (c d u U : ℝ) (hu : 0 ≤ u) (huU : u ≤ U)
    (h0 : 0 ≤ c) (hU : 0 ≤ c + d * U) : 0 ≤ c + d * u := by
  by_cases hUz : U = 0
  · have huz : u = 0 := by linarith
    simpa only [huz, mul_zero, add_zero] using h0
  · have hUp : 0 < U := lt_of_le_of_ne (hu.trans huU) (Ne.symm hUz)
    have h1 := mul_nonneg (sub_nonneg.mpr huU) h0
    have h2 := mul_nonneg hu hU
    by_contra hn
    have h3 := mul_neg_of_pos_of_neg hUp (lt_of_not_ge hn)
    nlinarith

theorem rectangle_nonneg (a b c d u v U V : ℝ) (hu : 0 ≤ u) (huU : u ≤ U)
    (hv : 0 ≤ v) (hvV : v ≤ V)
    (h00 : 0 ≤ a) (hU0 : 0 ≤ a + b * U) (h0V : 0 ≤ a + c * V)
    (hUV : 0 ≤ a + b * U + c * V + d * U * V) :
    0 ≤ a + b * u + c * v + d * u * v := by
  have h0 := affine_nonneg a c v V hv hvV h00 h0V
  have h1 : 0 ≤ (a + b * U) + (c + d * U) * v :=
    affine_nonneg (a + b * U) (c + d * U) v V hv hvV hU0 (by nlinarith [hUV])
  have h2 := affine_nonneg (a + c * v) (b + d * v) u U hu huU h0 (by nlinarith [h1])
  nlinarith

theorem three_column_nonneg (t p x y u v : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
    (hsquare : SquareBudgetBound t p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ t * (1 - x) ^ p)
    (hv0 : 0 ≤ v) (hv : v ≤ t * (1 - y) ^ p) :
    0 ≤ 1 - (t * x ^ p + u) - (t * y ^ p + v) +
      2 * (t * x ^ p + u) * (t * y ^ p + v) - 2 * (t * x ^ p) * (t * y ^ p) := by
  let a := t * x ^ p
  let b := t * y ^ p
  let U := t * (1 - x) ^ p
  let V := t * (1 - y) ^ p
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hpne : p ≠ 0 := by linarith
  have ha : 0 ≤ a := mul_nonneg ht0 (Real.rpow_nonneg hx p)
  have hb : 0 ≤ b := mul_nonneg ht0 (Real.rpow_nonneg hy p)
  have hU : 0 ≤ U := mul_nonneg ht0 (Real.rpow_nonneg (by linarith) p)
  have hV : 0 ≤ V := mul_nonneg ht0 (Real.rpow_nonneg (by linarith) p)
  have hAt : a + U ≤ t := by
    have h1 := Real.rpow_le_self_of_le_one hx hx1 hp
    have h2 := Real.rpow_le_self_of_le_one (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1) hp
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ht0
    dsimp [a, U]
    nlinarith
  have hBt : b + V ≤ t := by
    have h1 := Real.rpow_le_self_of_le_one hy hy1 hp
    have h2 := Real.rpow_le_self_of_le_one (by linarith : 0 ≤ 1 - y) (by linarith : 1 - y ≤ 1) hp
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ht0
    dsimp [b, V]
    nlinarith
  have h00 : 0 ≤ 1 - a - b := by
    have h := hsquare x 0 y 0 hx (by norm_num) hy (by norm_num) (by linarith) (by linarith) hxy (by norm_num)
    simpa [squareSlack, Real.zero_rpow hpne, a, b] using h
  have hU0 : 0 ≤ 1 - a - b + (2 * b - 1) * U := by
    have h := hsquare x (1 - x) y 0 hx (by linarith) hy (by norm_num)
      (by linarith) (by linarith) hxy (by linarith)
    simp only [squareSlack, Real.zero_rpow hpne, mul_zero, add_zero] at h
    dsimp [a, b, U]
    nlinarith
  have h0V : 0 ≤ 1 - a - b + (2 * a - 1) * V := by
    have h := hsquare x 0 y (1 - y) hx (by norm_num) hy (by linarith)
      (by linarith) (by linarith) hxy (by linarith)
    simp only [squareSlack, Real.zero_rpow hpne, mul_zero, add_zero] at h
    dsimp [a, b, V]
    nlinarith
  have hUV : 0 ≤ 1 - (a + U) - (b + V) + 2 * (a + U) * (b + V) - 2 * a * b := by
    by_cases hxhalf : x ≤ 1 / 2
    · have hxa : a ≤ U := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx (by linarith : x ≤ 1 - x) hp0) ht0
      exact k2m_three_column_nonneg a b U V hb hV (add_nonneg ha hU)
        (hAt.trans ht1) (hBt.trans ht1) hxa
    · have hyhalf : y ≤ 1 / 2 := by linarith
      have hyb : b ≤ V := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hy (by linarith : y ≤ 1 - y) hp0) ht0
      have h := k2m_three_column_nonneg b a V U ha hU (add_nonneg hb hV)
        (hBt.trans ht1) (hAt.trans ht1) hyb
      nlinarith
  have hrect := rectangle_nonneg (1 - a - b) (2 * b - 1) (2 * a - 1) 2 u v U V
    hu0 hu hv0 hv h00 hU0 h0V (by nlinarith [hUV])
  change 0 ≤ 1 - (a + u) - (b + v) + 2 * (a + u) * (b + v) - 2 * a * b
  nlinarith

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem powered_row_bounds (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p) :
    0 ≤ rowMass t p x ∧ rowMass t p x ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg ht0 (Real.rpow_nonneg (hx i) p)), ?_⟩
  have hxi : ∀ i, x i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans hxs
  have hpow : (∑ i, x i ^ p) ≤ ∑ i, x i :=
    Finset.sum_le_sum (fun i _ => Real.rpow_le_self_of_le_one (hx i) (hxi i) hp)
  have h := mul_le_mul_of_nonneg_left (hpow.trans hxs) ht0
  have hrow : rowMass t p x ≤ t := by
    simpa only [rowMass, ← Finset.mul_sum, mul_one] using h
  exact hrow.trans ht1

theorem sum_pair_of_supported (f : I → ℝ) (i j : I) (hij : i ≠ j)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : (∑ k, f k) = f i + f j := by
  have h := Finset.sum_subset (Finset.subset_univ ({i, j} : Finset I)) (fun k _ hk => by
    apply hf k <;> intro heq <;> subst k <;> simp at hk)
  simpa [hij] using h.symm

omit [Fintype I] in
theorem support_pair_with [Nontrivial I] (s : Finset I) (hcard : s.card ≤ 2) (i : I) (hi : i ∈ s) :
    ∃ j : I, i ≠ j ∧ s ⊆ {i, j} := by
  have herase : (s.erase i).card ≤ 1 := by rw [Finset.card_erase_of_mem hi]; omega
  by_cases he : (s.erase i).Nonempty
  · obtain ⟨j, hj⟩ := he
    refine ⟨j, Ne.symm (Finset.mem_erase.mp hj).1, ?_⟩
    intro k hk
    by_cases hki : k = i
    · simp [hki]
    · have hke : k ∈ s.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
      have hkj := Finset.card_le_one.mp herase k hke j hj
      simp [hkj]
  · obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨j, Ne.symm hj, ?_⟩
    intro k hk
    have hki : k = i := by
      by_contra hn
      exact he ⟨k, Finset.mem_erase.mpr ⟨hn, hk⟩⟩
    simp [hki]

omit [DecidableEq I] in
/-- The sparse case separates disjoint supports, two columns, and three columns. -/
theorem two_sparse_rows_bound [Nontrivial I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1) (hy : y ∈ cappedSimplex x)
    (hsx : (positiveSupport x).card ≤ 2) (hsy : (positiveSupport y).card ≤ 2)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
    (hsquare : SquareBudgetBound t p) : twoRowValue t p x y ≤ 1 := by
  classical
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hy.1 i).1
  have hp0 : 0 ≤ p := by linarith
  have hpne : p ≠ 0 := by linarith
  have hxb := powered_row_bounds x hx hxs t p ht0 ht1 hp
  have hyb := powered_row_bounds y hy0 hy.2 t p ht0 ht1 hp
  by_cases hcommon : ∃ i, 0 < x i ∧ 0 < y i
  · obtain ⟨i, hxi, hyi⟩ := hcommon
    obtain ⟨j, hij, hxsub⟩ := support_pair_with (positiveSupport x) hsx i
      (by simp [positiveSupport, hxi])
    obtain ⟨k, hik, hysub⟩ := support_pair_with (positiveSupport y) hsy i
      (by simp [positiveSupport, hyi])
    have hxzero : ∀ l, l ≠ i → l ≠ j → x l = 0 := by
      intro l hli hlj
      apply le_antisymm _ (hx l)
      apply le_of_not_gt
      intro hl
      have hm := hxsub (show l ∈ positiveSupport x by simp [positiveSupport, hl])
      simp [hli, hlj] at hm
    have hyzero : ∀ l, l ≠ i → l ≠ k → y l = 0 := by
      intro l hli hlk
      apply le_antisymm _ (hy0 l)
      apply le_of_not_gt
      intro hl
      have hm := hysub (show l ∈ positiveSupport y by simp [positiveSupport, hl])
      simp [hli, hlk] at hm
    have hsumx : rowMass t p x = t * x i ^ p + t * x j ^ p :=
      sum_pair_of_supported _ i j hij (fun l hli hlj => by
        simp [hxzero l hli hlj, Real.zero_rpow hpne])
    have hsumy : rowMass t p y = t * y i ^ p + t * y k ^ p :=
      sum_pair_of_supported _ i k hik (fun l hli hlk => by
        simp [hyzero l hli hlk, Real.zero_rpow hpne])
    have hxij := (pair_le_sum x hx i j hij).trans hxs
    have hyik := (pair_le_sum y hy0 i k hik).trans hy.2
    have hcol : x i + y i ≤ 1 := by linarith [(hy.1 i).2]
    by_cases hjk : j = k
    · subst k
      have hdot : (∑ l, (t * x l ^ p) * (t * y l ^ p)) =
          (t * x i ^ p) * (t * y i ^ p) + (t * x j ^ p) * (t * y j ^ p) :=
        sum_pair_of_supported _ i j hij (fun l hli hlj => by
          simp [hxzero l hli hlj, Real.zero_rpow hpne])
      have hs := hsquare (x i) (x j) (y i) (y j) (hx i) (hx j) (hy0 i) (hy0 j)
        hxij hyik hcol (by linarith [(hy.1 j).2])
      unfold twoRowValue
      rw [hsumx, hsumy, hdot]
      unfold squareSlack at hs
      nlinarith
    · have hdot : (∑ l, (t * x l ^ p) * (t * y l ^ p)) =
          (t * x i ^ p) * (t * y i ^ p) := by
        apply Finset.sum_eq_single i
        · intro l _ hli
          by_cases hlj : l = j
          · subst l
            simp [hyzero j (Ne.symm hij) hjk, Real.zero_rpow hpne]
          · simp [hxzero l hli hlj, Real.zero_rpow hpne]
        · simp
      have hux : t * x j ^ p ≤ t * (1 - x i) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx j) (by linarith) hp0) ht0
      have hvy : t * y k ^ p ≤ t * (1 - y i) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy0 k) (by linarith) hp0) ht0
      have hs := three_column_nonneg t p (x i) (y i) (t * x j ^ p) (t * y k ^ p)
        ht0 ht1 hp hsquare (hx i) (hy0 i) hcol
        (mul_nonneg ht0 (Real.rpow_nonneg (hx j) p)) hux
        (mul_nonneg ht0 (Real.rpow_nonneg (hy0 k) p)) hvy
      unfold twoRowValue
      rw [hsumx, hsumy, hdot]
      linarith
  · have hdot : (∑ i, (t * x i ^ p) * (t * y i ^ p)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hxi : 0 < x i
      · have hyi : y i = 0 := le_antisymm (le_of_not_gt (fun h => hcommon ⟨i, hxi, h⟩)) (hy0 i)
        simp [hyi, Real.zero_rpow hpne]
      · have hxiz : x i = 0 := le_antisymm (le_of_not_gt hxi) (hx i)
        simp [hxiz, Real.zero_rpow hpne]
    have h1 := mul_nonneg (sub_nonneg.mpr hxb.2) (sub_nonneg.mpr hyb.2)
    have h2 := mul_nonneg hxb.1 hyb.1
    unfold twoRowValue
    rw [hdot]
    nlinarith

/-- The scalar inequality for all widths follows from its square input. -/
theorem arbitrary_width_bound [Nontrivial I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1) (hy : y ∈ cappedSimplex x)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
    (hsquare : SquareBudgetBound t p) : twoRowValue t p x y ≤ 1 := by
  obtain ⟨u, v, hu0, hus, hv, hgain, hsu, hsv⟩ := exists_two_sparse_rows x y hx hxs hy t p hp
  exact hgain.trans (two_sparse_rows_bound u v hu0 hus hv hsu hsv t p ht0 ht1 hp hsquare)

end

end UnifiedPSD.WidthTwoScalar
