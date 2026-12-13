import BinaryPairCuts
import RetentionCertificates

/-! # The complete pentagon tests from path minors

The hypotheses are precisely nonnegative squared coordinates, adjacent
budgets, and the five induced four-vertex path determinant inequalities.
The total-mass bound is derived here from these inequalities and the proved
weighted compatibility bound; no matching-polytope theorem is assumed.
-/

open scoped BigOperators

namespace UnifiedPSD.PentagonScalar

open GeneralPairCapacity BinaryPairCuts PairCapacityCuts RetentionCertificates

noncomputable section

def Compatible (i j : Fin 5) : Prop := j = i + 2 ∨ i = j + 2
instance : DecidableRel Compatible := fun i j =>
  inferInstanceAs (Decidable (j = i + 2 ∨ i = j + 2))

theorem compatible_symm : ∀ i j, Compatible i j → Compatible j i := by
  intro i j h
  exact h.symm

theorem compatible_triangle_free : ∀ i j k, Compatible i j → Compatible j k → Compatible k i → False := by
  decide

def Constraints (z : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, z i + z (i + 1) ≤ 1) ∧
    ∀ i, 0 ≤ 1 - z i - z (i + 1) - z (i + 2) + z i * z (i + 2)

theorem coordinate_le_one (z : Fin 5 → ℝ) (hz : Constraints z) (i : Fin 5) : z i ≤ 1 := by
  linarith [hz.2.1 i, hz.1 (i + 1)]

theorem total_le_two (z : Fin 5 → ℝ) (hz : Constraints z) : (∑ i, z i) ≤ 2 := by
  have hadj := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => hz.2.1 i)
  have hpath := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => hz.2.2 i)
  have hm := weighted_compatibility_bound Compatible compatible_symm compatible_triangle_free z hz.1
  norm_num [orderedQuadratic, neighborWeight, Compatible, Fin.sum_univ_succ] at hm
  norm_num [Fin.sum_univ_succ] at hadj hpath ⊢
  by_contra hn
  have hp : 0 < ((z 0 + z 1 + z 2 + z 3 + z 4) - 2) *
      (10 - (z 0 + z 1 + z 2 + z 3 + z 4)) := by
    apply mul_pos <;> linarith
  nlinarith

theorem two_disjoint_nonneg (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) : 0 ≤ 1 - a - b + 2 * a * b := by
  have h1 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  have h2 := mul_nonneg ha0 hb0
  nlinarith

theorem four_nonneg (z : Fin 5 → ℝ) (hz : Constraints z) (i : Fin 5) :
    0 ≤ 1 - z i - z (i + 1) - z (i + 2) - z (i + 3) +
      2 * (z i * z (i + 2) + z i * z (i + 3) + z (i + 1) * z (i + 3)) := by
  have hu := hz.2.2 i
  have hv := hz.2.2 (i + 1)
  have hb := hz.2.1 (i + 1)
  have e1 : i + 1 + 1 = i + 2 := by norm_num [add_assoc]
  have e2 : i + 1 + 2 = i + 3 := by norm_num [add_assoc]
  rw [e1, e2] at hv
  rw [e1] at hb
  have h := c5_four_edge_nonneg (z i) (z (i + 1)) (z (i + 2)) (z (i + 3))
    (hz.1 _) (hz.1 _) (hz.1 _) (hz.1 _)
    (by linarith)
    (by nlinarith)
    (by nlinarith)
  nlinarith

theorem full_nonneg (z : Fin 5 → ℝ) (hz : Constraints z) :
    0 ≤ pentagonSlack (z 0) (z 1) (z 2) (z 3) (z 4) := by
  by_cases hsmall : ∀ i, z i + z (i + 1) ≤ 1 / 2
  · exact c5_full_support_nonneg _ _ _ _ _ (hz.1 _) (hz.1 _) (hz.1 _) (hz.1 _) (hz.1 _)
      (hsmall 0) (hsmall 1) (hsmall 2) (hsmall 3) (hsmall 4)
  · push Not at hsmall
    obtain ⟨i, hi⟩ := hsmall
    have h4 := four_nonneg z hz (i + 4)
    have hprod : 0 ≤ z (i + 3) * (2 * (z i + z (i + 1)) - 1) :=
      mul_nonneg (hz.1 _) (by linarith)
    fin_cases i <;> norm_num [pentagonSlack] at h4 hprod ⊢ <;> nlinarith

theorem subsets_classification : ∀ S : Finset (Fin 5), ∃ i : Fin 5,
    S = ∅ ∨ S = {i} ∨ S = {i, i + 1} ∨ S = {i, i + 2} ∨
    S = {i, i + 1, i + 2} ∨ S = {i, i + 1, i + 3} ∨
    S = {i, i + 1, i + 2, i + 3} ∨ S = Finset.univ := by
  decide

/-- Every binary dual test holds, including all boundary cases. -/
theorem all_binary_tests (z : Fin 5 → ℝ) (hz : Constraints z) :
    ∀ S : Finset (Fin 5), 0 ≤ binarySlack Compatible z S := by
  intro S
  obtain ⟨i, hS⟩ := subsets_classification S
  rcases hS with hS | hS | hS | hS | hS | hS | hS | hS
  · subst S
    simp [binarySlack, indicator]
  · subst S
    have h := coordinate_le_one z hz i
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h ⊢ <;> linarith
  · subst S
    have h := hz.2.1 i
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h ⊢ <;> linarith
  · subst S
    have h := two_disjoint_nonneg (z i) (z (i + 2)) (hz.1 _) (hz.1 _)
      (coordinate_le_one z hz _) (coordinate_le_one z hz _)
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h ⊢ <;> nlinarith
  · subst S
    have h := hz.2.2 i
    have hp := mul_nonneg (hz.1 i) (hz.1 (i + 2))
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h hp ⊢ <;> nlinarith
  · subst S
    have h := two_disjoint_nonneg (z i + z (i + 1)) (z (i + 3))
      (add_nonneg (hz.1 _) (hz.1 _)) (hz.1 _) (hz.2.1 i) (coordinate_le_one z hz _)
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h ⊢ <;> nlinarith
  · subst S
    have h := four_nonneg z hz i
    fin_cases i <;> norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ] at h ⊢ <;> nlinarith
  · subst S
    have h := full_nonneg z hz
    norm_num [binarySlack, indicator, kernel, Compatible, Fin.sum_univ_succ, pentagonSlack] at h ⊢
    nlinarith

end

end UnifiedPSD.PentagonScalar
