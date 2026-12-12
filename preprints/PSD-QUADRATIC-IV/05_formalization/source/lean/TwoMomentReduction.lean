import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# A finite linear reduction with two equality constraints

Starting from any nonnegative finite vector, this module constructs a
nonnegative vector with at most two positive coordinates, the same total
mass and prescribed linear moment, and no smaller linear objective. The
proof constructs a three-coordinate null direction, moves to the first
boundary point, and iterates by strict support-cardinality induction.
No LP optimizer, sparsity conclusion, or external oracle is assumed.
-/

open scoped BigOperators

namespace UnifiedPSD.TwoMomentReduction

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def positiveSupport (p : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => 0 < p i)

def linearValue (a p : ι → ℝ) : ℝ := ∑ i, a i * p i

def tripleVector (i j k : ι) (x y z : ℝ) : ι → ℝ :=
  fun l => (if l = i then x else 0) + (if l = j then y else 0) + (if l = k then z else 0)

theorem tripleVector_sum (i j k : ι) (x y z : ℝ) :
    (∑ l, tripleVector i j k x y z l) = x + y + z := by
  simp [tripleVector, Finset.sum_add_distrib]

theorem linearValue_tripleVector (a : ι → ℝ) (i j k : ι) (x y z : ℝ) :
    linearValue a (tripleVector i j k x y z) = a i * x + a j * y + a k * z := by
  simp [linearValue, tripleVector, mul_add, Finset.sum_add_distrib, mul_ite]

omit [DecidableEq ι] in
theorem linearValue_neg (a h : ι → ℝ) :
    linearValue a (fun i => -h i) = -linearValue a h := by
  simp [linearValue]

/-- Three positive coordinates contain a nonzero direction preserving mass
and one prescribed moment. Its orientation improves the other objective. -/
theorem exists_improving_direction (a b p : ι → ℝ)
    (hcard : 2 < (positiveSupport p).card) :
    ∃ h : ι → ℝ, (∑ i, h i) = 0 ∧ linearValue b h = 0 ∧
      0 ≤ linearValue a h ∧ (∃ i, h i ≠ 0) ∧ (∀ i, h i ≠ 0 → 0 < p i) := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hcard
  have hpi := (Finset.mem_filter.mp hi).2
  have hpj := (Finset.mem_filter.mp hj).2
  have hpk := (Finset.mem_filter.mp hk).2
  have hd : ∃ d : ι → ℝ, (∑ i, d i) = 0 ∧ linearValue b d = 0 ∧
      (∃ i, d i ≠ 0) ∧ (∀ i, d i ≠ 0 → 0 < p i) := by
    have hsupp (x y z : ℝ) (l : ι) (hl : tripleVector i j k x y z l ≠ 0) : 0 < p l := by
      by_cases hli : l = i
      · simpa only [hli] using hpi
      · by_cases hlj : l = j
        · simpa only [hlj] using hpj
        · by_cases hlk : l = k
          · simpa only [hlk] using hpk
          · exact (hl (by simp [tripleVector, hli, hlj, hlk])).elim
    by_cases he : b i = b j
    · refine ⟨tripleVector i j k 1 (-1) 0, ?_, ?_, ?_, hsupp 1 (-1) 0⟩
      · rw [tripleVector_sum]
        norm_num
      · rw [linearValue_tripleVector, he]
        ring
      · exact ⟨i, by simp [tripleVector, hij]⟩
    · refine ⟨tripleVector i j k (b j - b k) (b k - b i) (b i - b j), ?_, ?_, ?_,
        hsupp _ _ _⟩
      · rw [tripleVector_sum]
        ring
      · rw [linearValue_tripleVector]
        ring
      · refine ⟨k, ?_⟩
        simpa [tripleVector, Ne.symm hik, Ne.symm hjk] using sub_ne_zero.mpr he
  obtain ⟨d, hmass, hmoment, hnz, hactive⟩ := hd
  by_cases ha : 0 ≤ linearValue a d
  · exact ⟨d, hmass, hmoment, ha, hnz, hactive⟩
  · refine ⟨fun i => -d i, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hmass]
    · rw [linearValue_neg, hmoment, neg_zero]
    · rw [linearValue_neg]
      linarith
    · obtain ⟨i, hi⟩ := hnz
      exact ⟨i, neg_ne_zero.mpr hi⟩
    · intro i hi
      exact hactive i (neg_ne_zero.mp hi)

omit [DecidableEq ι] in
theorem exists_negative_of_sum_zero (h : ι → ℝ) (hsum : (∑ i, h i) = 0)
    (hnz : ∃ i, h i ≠ 0) : ∃ i, h i < 0 := by
  by_contra hn
  push Not at hn
  have hz : ∀ i, h i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum i (Finset.mem_univ i)
  obtain ⟨i, hi⟩ := hnz
  exact hi (hz i)

omit [DecidableEq ι] in
/-- A finite feasible boundary step strictly removes a positive coordinate. -/
theorem boundary_step (a b p h : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmass : (∑ i, h i) = 0) (hmoment : linearValue b h = 0)
    (hgain : 0 ≤ linearValue a h) (hnz : ∃ i, h i ≠ 0)
    (hactive : ∀ i, h i ≠ 0 → 0 < p i) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = ∑ i, p i ∧
      linearValue b q = linearValue b p ∧ linearValue a p ≤ linearValue a q ∧
      positiveSupport q ⊂ positiveSupport p := by
  classical
  let N := Finset.univ.filter (fun i => h i < 0)
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := exists_negative_of_sum_zero h hmass hnz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratios : Finset ℝ := N.image (fun i => p i / (-h i))
  have hr : ratios.Nonempty := hN.image _
  let t : ℝ := ratios.min' hr
  have ht : 0 < t := by
    apply (Finset.lt_min'_iff ratios hr).mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hhi : h i < 0 := (Finset.mem_filter.mp hi).2
    exact div_pos (hactive i (ne_of_lt hhi)) (neg_pos.mpr hhi)
  have htbound (i : ι) (hi : h i < 0) : t ≤ p i / (-h i) :=
    Finset.min'_le ratios _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
  have hboundary : ∃ i, h i < 0 ∧ t = p i / (-h i) := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hr)
    exact ⟨i, (Finset.mem_filter.mp hi).2, he.symm⟩
  let q : ι → ℝ := fun i => p i + t * h i
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_cases hi : h i < 0
    · have hh := (le_div_iff₀ (neg_pos.mpr hi)).mp (htbound i hi)
      dsimp [q]
      nlinarith
    · exact add_nonneg (hp i) (mul_nonneg ht.le (le_of_not_gt hi))
  have hvalue (w : ι → ℝ) : linearValue w q = linearValue w p + t * linearValue w h := by
    unfold linearValue
    simp only [q, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsubset : positiveSupport q ⊆ positiveSupport p := by
    intro i hi
    have hqi : 0 < q i := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hpi
    have hpz : p i = 0 := le_antisymm (le_of_not_gt hpi) (hp i)
    have hhz : h i = 0 := by
      by_contra hh
      have hpos := hactive i hh
      linarith
    simp [q, hpz, hhz] at hqi
  refine ⟨q, hq, ?_, ?_, ?_, ⟨hsubset, ?_⟩⟩
  · simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, hmass]
  · rw [hvalue, hmoment, mul_zero, add_zero]
  · rw [hvalue]
    exact le_add_of_nonneg_right (mul_nonneg ht.le hgain)
  · intro hreverse
    obtain ⟨i, hi, he⟩ := hboundary
    have hpi := hactive i (ne_of_lt hi)
    have hqi := (Finset.mem_filter.mp (hreverse
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩))).2
    have hz : q i = 0 := by
      dsimp [q]
      rw [he]
      have hh : h i ≠ 0 := ne_of_lt hi
      field_simp
      ring
    linarith

/-- Exact two-coordinate linear reduction, obtained by finite induction. -/
theorem exists_two_supported (a b p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = ∑ i, p i ∧
      linearValue b q = linearValue b p ∧ linearValue a p ≤ linearValue a q ∧
      positiveSupport q ⊆ positiveSupport p ∧ (positiveSupport q).card ≤ 2 := by
  suffices main : ∀ n : ℕ, ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      (positiveSupport p).card ≤ n →
      ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = ∑ i, p i ∧
        linearValue b q = linearValue b p ∧ linearValue a p ≤ linearValue a q ∧
        positiveSupport q ⊆ positiveSupport p ∧ (positiveSupport q).card ≤ 2 by
    exact main (positiveSupport p).card p hp le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hcard
    by_cases hsmall : (positiveSupport p).card ≤ 2
    · exact ⟨p, hp, rfl, rfl, le_rfl, Finset.Subset.refl _, hsmall⟩
    · obtain ⟨h, hmass, hmoment, hgain, hnz, hactive⟩ :=
        exists_improving_direction a b p (by omega)
      obtain ⟨q, hq, hqm, hqb, hqa, hqs⟩ :=
        boundary_step a b p h hp hmass hmoment hgain hnz hactive
      have hlt : (positiveSupport q).card < n :=
        (Finset.card_lt_card hqs).trans_le hcard
      obtain ⟨r, hr, hrm, hrb, hra, hrs, hrc⟩ := ih _ hlt q hq le_rfl
      exact ⟨r, hr, hrm.trans hqm, hrb.trans hqb, hqa.trans hra, hrs.trans hqs.1, hrc⟩

end

end UnifiedPSD.TwoMomentReduction
