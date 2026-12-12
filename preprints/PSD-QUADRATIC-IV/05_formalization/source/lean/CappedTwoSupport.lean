import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Two-coordinate maxima on complementary capped simplices

For nonnegative x of mass at most one, every continuous convex objective on
0≤yᵢ≤1−xᵢ, Σyᵢ≤1 has a maximizer with at most two positive coordinates.
The extreme-point argument and all perturbations are proved here.
-/

open scoped BigOperators

namespace UnifiedPSD.CappedTwoSupport

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A continuous convex function on a nonempty compact set has an extreme
maximizer. The extreme point is taken in its compact maximum level set. -/
theorem exists_extreme_max (S : Set (I → ℝ)) (hS : IsCompact S) (hne : S.Nonempty)
    (f : (I → ℝ) → ℝ) (hf : Continuous f) (hconv : ConvexOn ℝ S f) :
    ∃ q ∈ S.extremePoints ℝ, ∀ p ∈ S, f p ≤ f q := by
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
  let T := S ∩ {y | f y = f x}
  have hT : IsCompact T := hS.inter_right (isClosed_eq hf continuous_const)
  have hTne : T.Nonempty := ⟨x, hx, rfl⟩
  obtain ⟨q, hq⟩ := hT.extremePoints_nonempty hTne
  have hqS : q ∈ S := hq.1.1
  have hqf : f q = f x := hq.1.2
  refine ⟨q, ⟨hqS, ?_⟩, fun p hp => (hmax hp).trans_eq hqf.symm⟩
  intro u hu v hv hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hcv := hconv.2 hu hv ha.le hb.le hab
  rw [heq, hqf] at hcv
  simp only [smul_eq_mul] at hcv
  have hscale : (a + b) * f x = f x := by rw [hab, one_mul]
  have huf : f u = f x := by
    apply le_antisymm (hmax hu)
    by_contra hn
    have hpos := mul_pos ha (sub_pos.mpr (lt_of_not_ge hn))
    have hbound := mul_le_mul_of_nonneg_left (hmax hv) hb.le
    nlinarith
  have hvf : f v = f x := by
    apply le_antisymm (hmax hv)
    by_contra hn
    have hpos := mul_pos hb (sub_pos.mpr (lt_of_not_ge hn))
    have hbound := mul_le_mul_of_nonneg_left (hmax hu) ha.le
    nlinarith
  exact hq.2 ⟨hu, huf⟩ ⟨hv, hvf⟩ ⟨a, b, ha, hb, hab, heq⟩

def cappedSimplex (x : I → ℝ) : Set (I → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1 - x i) ∧ (∑ i, y i) ≤ 1}

def positiveSupport (y : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0 < y i)

omit [DecidableEq I] in
theorem cappedSimplex_compact (x : I → ℝ) : IsCompact (cappedSimplex x) := by
  have heq : cappedSimplex x = Set.Icc (fun _ => (0 : ℝ)) (fun i => 1 - x i) ∩
      {y : I → ℝ | (∑ i, y i) ≤ 1} := by
    ext y
    simp only [cappedSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
      forall_and]
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

omit [DecidableEq I] in
theorem cappedSimplex_convex (x : I → ℝ) : Convex ℝ (cappedSimplex x) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb (hv.1 i).1)
  · change a * u i + b * v i ≤ 1 - x i
    have h1 := mul_le_mul_of_nonneg_left (hu.1 i).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hv.1 i).2 hb
    have hscale : (a + b) * (1 - x i) = 1 - x i := by rw [hab, one_mul]
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hu.2 ha
    have h2 := mul_le_mul_of_nonneg_left hv.2 hb
    nlinarith

theorem pair_le_sum (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (i j : I) (hij : i ≠ j) :
    x i + x j ≤ ∑ k, x k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset I))
    (fun k _ _ => hx k)
  simpa [hij] using h

theorem triple_le_sum (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    x i + x j + x k ≤ ∑ l, x l := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j, k} : Finset I))
    (fun l _ _ => hx l)
  simpa [hij, hik, hjk, add_assoc] using h

/-- Two coordinates strictly between their lower and upper bounds prevent
extremality by equal-and-opposite perturbations. -/
theorem not_extreme_of_two_interior (x q : I → ℝ) (hq : q ∈ cappedSimplex x)
    (i j : I) (hij : i ≠ j) (hi0 : 0 < q i) (hi1 : q i < 1 - x i)
    (hj0 : 0 < q j) (hj1 : q j < 1 - x j) : q ∉ (cappedSimplex x).extremePoints ℝ := by
  let eps := min (min (q i) (1 - x i - q i)) (min (q j) (1 - x j - q j))
  have heps : 0 < eps := lt_min (lt_min hi0 (by linarith)) (lt_min hj0 (by linarith))
  have hiL : eps ≤ q i := (min_le_left _ _).trans (min_le_left _ _)
  have hiU : eps ≤ 1 - x i - q i := (min_le_left _ _).trans (min_le_right _ _)
  have hjL : eps ≤ q j := (min_le_right _ _).trans (min_le_left _ _)
  have hjU : eps ≤ 1 - x j - q j := (min_le_right _ _).trans (min_le_right _ _)
  let d : I → ℝ := fun k => (if k = i then eps else 0) - (if k = j then eps else 0)
  have hsum : (∑ k, d k) = 0 := by simp [d, Finset.sum_sub_distrib]
  have hp : q + d ∈ cappedSimplex x := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hki : k = i
      · subst k
        simp only [Pi.add_apply, d, ite_true, hij, ite_false, sub_zero]
        constructor <;> linarith
      · by_cases hkj : k = j
        · subst k
          simp only [Pi.add_apply, d, Ne.symm hij, ite_false, ite_true, zero_sub]
          constructor <;> linarith
        · simpa only [Pi.add_apply, d, hki, hkj, ite_false, sub_zero, add_zero] using hq.1 k
    · change (∑ k, (q k + d k)) ≤ 1
      rw [Finset.sum_add_distrib, hsum, add_zero]
      exact hq.2
  have hm : q - d ∈ cappedSimplex x := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hki : k = i
      · subst k
        simp only [Pi.sub_apply, d, ite_true, hij, ite_false, sub_zero]
        constructor <;> linarith
      · by_cases hkj : k = j
        · subst k
          simp only [Pi.sub_apply, d, Ne.symm hij, ite_false, ite_true, zero_sub]
          constructor <;> linarith
        · simpa only [Pi.sub_apply, d, hki, hkj, ite_false, sub_zero] using hq.1 k
    · change (∑ k, (q k - d k)) ≤ 1
      rw [Finset.sum_sub_distrib, hsum, sub_zero]
      exact hq.2
  intro hext
  have heq := hext.2 hp hm (mem_openSegment_add_sub (𝕜 := ℝ) q d)
  have heqi := congrFun heq i
  simp only [Pi.add_apply, d, ite_true, hij, ite_false, sub_zero] at heqi
  linarith

/-- Under complementary row caps, an extreme point has at most two positive
entries. This uses the other row's total budget, not a sparsity premise. -/
theorem extreme_support_le_two (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1)
    (q : I → ℝ) (hext : q ∈ (cappedSimplex x).extremePoints ℝ) :
    (positiveSupport q).card ≤ 2 := by
  have hq := hext.1
  by_contra hn
  have hcard : 2 < (positiveSupport q).card := by omega
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hcard
  have hqi : 0 < q i := (Finset.mem_filter.mp hi).2
  have hqj : 0 < q j := (Finset.mem_filter.mp hj).2
  have hqk : 0 < q k := (Finset.mem_filter.mp hk).2
  have hmass := triple_le_sum q (fun l => (hq.1 l).1) i j k hij hik hjk
  have hijsum := (pair_le_sum x hx i j hij).trans hxs
  have hiksum := (pair_le_sum x hx i k hik).trans hxs
  have hjksum := (pair_le_sum x hx j k hjk).trans hxs
  have hnotij : ¬ (q i = 1 - x i ∧ q j = 1 - x j) := by rintro ⟨h1, h2⟩; nlinarith [hq.2]
  have hnotik : ¬ (q i = 1 - x i ∧ q k = 1 - x k) := by rintro ⟨h1, h2⟩; nlinarith [hq.2]
  have hnotjk : ¬ (q j = 1 - x j ∧ q k = 1 - x k) := by rintro ⟨h1, h2⟩; nlinarith [hq.2]
  by_cases hieq : q i = 1 - x i
  · have hjne : q j ≠ 1 - x j := fun hj' => hnotij ⟨hieq, hj'⟩
    have hkne : q k ≠ 1 - x k := fun hk' => hnotik ⟨hieq, hk'⟩
    exact not_extreme_of_two_interior x q hq j k hjk hqj
      (lt_of_le_of_ne (hq.1 j).2 hjne) hqk
      (lt_of_le_of_ne (hq.1 k).2 hkne) hext
  · by_cases hjeq : q j = 1 - x j
    · have hkne : q k ≠ 1 - x k := fun hk' => hnotjk ⟨hjeq, hk'⟩
      exact not_extreme_of_two_interior x q hq i k hik hqi
        (lt_of_le_of_ne (hq.1 i).2 hieq) hqk
        (lt_of_le_of_ne (hq.1 k).2 hkne) hext
    · exact not_extreme_of_two_interior x q hq i j hij hqi
        (lt_of_le_of_ne (hq.1 i).2 hieq) hqj
        (lt_of_le_of_ne (hq.1 j).2 hjeq) hext

/-- The complete convex reduction used in the width-two argument. -/
theorem exists_two_supported_max (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1)
    (y : I → ℝ) (hy : y ∈ cappedSimplex x)
    (f : (I → ℝ) → ℝ) (hf : Continuous f) (hconv : ConvexOn ℝ (cappedSimplex x) f) :
    ∃ q : I → ℝ, q ∈ cappedSimplex x ∧ f y ≤ f q ∧ (positiveSupport q).card ≤ 2 := by
  obtain ⟨q, hq, hmax⟩ := exists_extreme_max (cappedSimplex x) (cappedSimplex_compact x)
    ⟨y, hy⟩ f hf hconv
  exact ⟨q, hq.1, hmax y hy, extreme_support_le_two x hx hxs q hq⟩

end

end UnifiedPSD.CappedTwoSupport
