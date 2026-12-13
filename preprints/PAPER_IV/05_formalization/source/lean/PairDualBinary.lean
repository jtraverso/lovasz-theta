import PairPackingDual
import PentagonLaw

/-! # Exact binary feasibility tests, proved by rounding doubled cuts -/

namespace UnifiedPSD.PairDualBinary

open PairPackingDual BinaryPairCuts PairCapacityCuts GeneralPairCapacity

noncomputable section
open scoped Classical

variable {E : Type*} [Fintype E] [DecidableEq E]
variable (C : E → E → Prop) [DecidableRel C]

def binaryDual (S : Finset E) (i : E) : ℝ := 1 - indicator S i

omit [Fintype E] in
theorem binaryDual_mem_cube (S : Finset E) : binaryDual S ∈ cube := by
  intro i
  simp only [binaryDual, indicator]
  split_ifs <;> norm_num

theorem dual_at_binary (z : E → ℝ) (S : Finset E) :
    dualValue z (pairCap C z) (binaryDual S) = (∑ i, z i) - 1 + binarySlack C z S := by
  have hp (i j : E) :
      pairCap C z i j * max 0 (1 - binaryDual S i - binaryDual S j) / 2 =
        kernel C z i j * indicator S i * indicator S j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hc : C i j <;>
      simp [binaryDual, indicator, pairCap, kernel, hi, hj, hc]
    all_goals ring
  unfold dualValue binarySlack
  simp_rw [Finset.sum_div, hp]
  have hl : (∑ i, z i * binaryDual S i) = (∑ i, z i) - ∑ i, z i * indicator S i := by
    simp [binaryDual, mul_sub, Finset.sum_sub_distrib]
  rw [hl]
  ring

omit [DecidableEq E] in
theorem dual_at_half (z : E → ℝ) :
    dualValue z (pairCap C z) (fun _ => 1 / 2) = (∑ i, z i) / 2 := by
  norm_num [dualValue]
  simp only [div_eq_mul_inv, Finset.sum_mul, one_mul]

theorem binary_tests_necessary (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) (h : Nonempty (FeasiblePairMasses C z)) :
    ∀ S : Finset E, 0 ≤ binarySlack C z S := by
  intro S
  have ht := (pairMasses_iff_dual_tests C hs z hz).mp h (binaryDual S)
    (binaryDual_mem_cube S)
  rw [dual_at_binary] at ht
  linarith

/-- When compatibility is bipartite, the finite family of binary tests is
necessary and sufficient for one simultaneous pair-mass solution. -/
theorem bipartite_iff_binary (hs : ∀ i j, C i j → C j i)
    (color : E → Bool) (hcolor : ∀ i j, C i j → color i ≠ color j)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonempty (FeasiblePairMasses C z) ↔ ∀ S : Finset E, 0 ≤ binarySlack C z S := by
  constructor
  · exact binary_tests_necessary C hs z hz
  · intro hb
    exact pairMassesOfCutTests C hs z hz (cutTests_of_bipartite C hs color hcolor z hz hb)

/-- The pentagon needs exactly the binary tests and its total-mass test.
The proof rounds every nonsymmetric doubled cut on a deleted pentagon. -/
theorem pentagon_iff_binary_and_mass (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonempty (FeasiblePairMasses PentagonScalar.Compatible z) ↔
      (∀ S : Finset (Fin 5), 0 ≤ binarySlack PentagonScalar.Compatible z S) ∧
        (∑ i, z i) ≤ 2 := by
  constructor
  · intro hp
    refine ⟨binary_tests_necessary PentagonScalar.Compatible PentagonScalar.compatible_symm z hz hp,
      ?_⟩
    have ht := (pairMasses_iff_dual_tests PentagonScalar.Compatible
      PentagonScalar.compatible_symm z hz).mp hp (fun _ => 1 / 2)
        (by intro i; norm_num)
    rw [dual_at_half] at ht
    linarith
  · rintro ⟨hb, hm⟩
    apply pairMassesOfCutTests PentagonScalar.Compatible PentagonScalar.compatible_symm z hz
    intro A B
    by_cases hAB : A = B
    · subst B
      have hsum := Finset.sum_compl_add_sum A z
      have hcap : 0 ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, pairCap PentagonScalar.Compatible z i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          pairCap_nonneg PentagonScalar.Compatible z hz i j
      linarith
    · have hex : ∃ k : Fin 5, ¬ (k ∈ A ↔ k ∈ B) := by
        by_contra! h
        exact hAB (Finset.ext h)
      obtain ⟨k, hk⟩ := hex
      apply rounded_cut_nonneg PentagonScalar.Compatible PentagonScalar.compatible_symm z hz
        A B (PentagonLaw.deletionColor k)
      · intro i j hij hi hj
        exact PentagonLaw.deletionColor_valid k i j hij (fun hik => hk (hik ▸ hi))
          (fun hjk => hk (hjk ▸ hj))
      · exact hb

end
end UnifiedPSD.PairDualBinary
