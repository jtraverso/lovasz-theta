import PairCapacityCuts

/-! # Binary rounding of doubled pair-capacity cuts

When the fractional part of a cut admits a two-coloring, two binary tests
dominate that cut. This proves the relevant dual reduction without assuming
linear-programming duality or integrality of a polytope.
-/

open scoped BigOperators

namespace UnifiedPSD.BinaryPairCuts

open PairCapacityCuts

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]
variable (C : E → E → Prop) [DecidableRel C]

def indicator (S : Finset E) (i : E) : ℝ := if i ∈ S then 1 else 0

def kernel (z : E → ℝ) (i j : E) : ℝ := if C i j then z i * z j else 0

def binarySlack (z : E → ℝ) (S : Finset E) : ℝ :=
  1 - (∑ i, z i * indicator S i) +
    ∑ i, ∑ j, kernel C z i j * indicator S i * indicator S j

def roundedSet (A B : Finset E) (color : E → Bool) (side : Bool) : Finset E :=
  Finset.univ.filter (fun i => (i ∈ A ∧ i ∉ B) ∨ ((i ∈ A ↔ i ∈ B) ∧ color i = side))

omit [Fintype E] in
theorem indicator_nonneg (S : Finset E) (i : E) : 0 ≤ indicator S i := by
  unfold indicator
  split_ifs <;> norm_num

theorem rounded_indicator_sum (A B : Finset E) (color : E → Bool) (i : E) :
    indicator (roundedSet A B color false) i + indicator (roundedSet A B color true) i =
      1 + indicator A i - indicator B i := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> cases hcolor : color i <;>
    simp [indicator, roundedSet, ha, hb, hcolor]

theorem rounded_indicator_product (A B : Finset E) (color : E → Bool) (i j : E)
    (hcolor : (i ∈ A ↔ i ∈ B) → (j ∈ A ↔ j ∈ B) → color i ≠ color j) :
    indicator (roundedSet A B color false) i * indicator (roundedSet A B color false) j +
      indicator (roundedSet A B color true) i * indicator (roundedSet A B color true) j ≤
      indicator A i * (1 - indicator B j) + indicator A j * (1 - indicator B i) := by
  by_cases hai : i ∈ A <;> by_cases hbi : i ∈ B <;>
    by_cases haj : j ∈ A <;> by_cases hbj : j ∈ B <;>
      cases hci : color i <;> cases hcj : color j <;>
        simp_all [indicator, roundedSet]

theorem binarySlack_sum_identity (z : E → ℝ) (A B : Finset E) (color : E → Bool) :
    binarySlack C z (roundedSet A B color false) +
      binarySlack C z (roundedSet A B color true) =
      2 - (∑ i, z i) - (∑ i, z i * indicator A i) + (∑ i, z i * indicator B i) +
        ∑ i, ∑ j, kernel C z i j *
          (indicator (roundedSet A B color false) i * indicator (roundedSet A B color false) j +
           indicator (roundedSet A B color true) i * indicator (roundedSet A B color true) j) := by
  have hl : (∑ i, z i * indicator (roundedSet A B color false) i) +
      (∑ i, z i * indicator (roundedSet A B color true) i) =
      (∑ i, z i) + (∑ i, z i * indicator A i) - (∑ i, z i * indicator B i) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, rounded_indicator_sum, mul_sub, mul_add, mul_one,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hq : (∑ i, ∑ j, kernel C z i j *
          (indicator (roundedSet A B color false) i * indicator (roundedSet A B color false) j +
           indicator (roundedSet A B color true) i * indicator (roundedSet A B color true) j)) =
      (∑ i, ∑ j, kernel C z i j * indicator (roundedSet A B color false) i *
        indicator (roundedSet A B color false) j) +
      ∑ i, ∑ j, kernel C z i j * indicator (roundedSet A B color true) i *
        indicator (roundedSet A B color true) j := by
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  unfold binarySlack
  rw [hq]
  linarith

theorem cut_quadratic_identity (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (A B : Finset E) :
    (∑ i, ∑ j, kernel C z i j *
      (indicator A i * (1 - indicator B j) + indicator A j * (1 - indicator B i))) =
      ∑ i ∈ A, ∑ j ∈ Bᶜ, pairCap C z i j := by
  have hsym : ∀ i j, kernel C z i j = kernel C z j i := by
    intro i j
    have hC : C i j ↔ C j i := ⟨hs i j, hs j i⟩
    simp only [kernel, hC]
    split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  have heq : (∑ i, ∑ j, kernel C z i j * (indicator A j * (1 - indicator B i))) =
      ∑ i, ∑ j, kernel C z i j * (indicator A i * (1 - indicator B j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  rw [heq, ← two_mul]
  have hterm : ∀ i j, 2 * (kernel C z i j * (indicator A i * (1 - indicator B j))) =
      if i ∈ A then if j ∈ Bᶜ then pairCap C z i j else 0 else 0 := by
    intro i j
    by_cases ha : i ∈ A <;> by_cases hb : j ∈ B <;> by_cases hC : C i j <;>
      simp [indicator, kernel, pairCap, ha, hb, hC, mul_assoc]
  simp_rw [Finset.mul_sum, hterm]
  simp
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter, Finset.sum_filter]
  simp only [ite_not]

theorem rounded_cut_nonneg (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) (A B : Finset E) (color : E → Bool)
    (hcolor : ∀ i j, C i j → (i ∈ A ↔ i ∈ B) → (j ∈ A ↔ j ∈ B) → color i ≠ color j)
    (hbinary : ∀ S : Finset E, 0 ≤ binarySlack C z S) :
    2 * ((∑ i, z i) - 1) ≤ (∑ i ∈ Aᶜ, z i) + (∑ j ∈ B, z j) +
      ∑ i ∈ A, ∑ j ∈ Bᶜ, pairCap C z i j := by
  have hq : (∑ i, ∑ j, kernel C z i j *
      (indicator (roundedSet A B color false) i * indicator (roundedSet A B color false) j +
       indicator (roundedSet A B color true) i * indicator (roundedSet A B color true) j)) ≤
      ∑ i ∈ A, ∑ j ∈ Bᶜ, pairCap C z i j := by
    rw [← cut_quadratic_identity C hs]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hC : C i j
    · exact mul_le_mul_of_nonneg_left
        (rounded_indicator_product A B color i j (hcolor i j hC))
        (by simpa only [kernel, hC, ite_true] using mul_nonneg (hz i) (hz j))
    · simp only [kernel, hC, ite_false, zero_mul, le_refl]
  have hslack := add_nonneg (hbinary (roundedSet A B color false))
    (hbinary (roundedSet A B color true))
  rw [binarySlack_sum_identity C z A B color] at hslack
  have hA : (∑ i, z i * indicator A i) = ∑ i ∈ A, z i := by
    simp [indicator, mul_ite]
  have hB : (∑ i, z i * indicator B i) = ∑ i ∈ B, z i := by
    simp [indicator, mul_ite]
  rw [hA, hB] at hslack
  have hsplit := Finset.sum_add_sum_compl A z
  linarith

/-- For a bipartite compatibility relation every doubled cut can be rounded,
so the binary tests alone imply the full pair-capacity criterion. -/
theorem cutTests_of_bipartite (hs : ∀ i j, C i j → C j i)
    (color : E → Bool) (hcolor : ∀ i j, C i j → color i ≠ color j)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hbinary : ∀ S : Finset E, 0 ≤ binarySlack C z S) : CutTests C z := by
  intro A B
  exact rounded_cut_nonneg C hs z hz A B color (fun i j h _ _ => hcolor i j h) hbinary

end

end UnifiedPSD.BinaryPairCuts
