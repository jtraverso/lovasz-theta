import PentagonScalar

/-! # Existence of one pentagon Poisson law from path-minor constraints

Every proper induced subgraph of the compatibility pentagon is bipartite.
The binary rounding lemma therefore handles every nonsymmetric doubled cut;
the symmetric cuts use the derived total-mass bound. The finite capacity
theorem then constructs one law satisfying all tests simultaneously.
-/

open scoped BigOperators

namespace UnifiedPSD.PentagonLaw

open PentagonScalar BinaryPairCuts PairCapacityCuts GeneralPairCapacity PoissonRankTwo

noncomputable section

def deletionColor (k i : Fin 5) : Bool := decide ((i - k).val ≤ 2)

theorem deletionColor_valid : ∀ k i j : Fin 5, Compatible i j → i ≠ k → j ≠ k →
    deletionColor k i ≠ deletionColor k j := by
  decide

theorem cutTests_of_constraints (z : Fin 5 → ℝ) (hz : Constraints z) :
    CutTests Compatible z := by
  intro A B
  by_cases hAB : A = B
  · subst B
    have hm := total_le_two z hz
    have hsum := Finset.sum_compl_add_sum A z
    have hcap : 0 ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, pairCap Compatible z i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => pairCap_nonneg Compatible z hz.1 i j))
    linarith
  · have hex : ∃ k : Fin 5, ¬ (k ∈ A ↔ k ∈ B) := by
      by_contra! h
      exact hAB (Finset.ext h)
    obtain ⟨k, hk⟩ := hex
    apply rounded_cut_nonneg Compatible compatible_symm z hz.1 A B (deletionColor k)
    · intro i j hij hi hj
      exact deletionColor_valid k i j hij (fun hik => hk (hik ▸ hi))
        (fun hjk => hk (hjk ▸ hj))
    · exact all_binary_tests z hz

/-- Every pentagon coordinate vector satisfying the PSD-derived path-minor
constraints has an actual finite Poisson law with those exact marginals. -/
theorem exists_poisson_law (z : Fin 5 → ℝ) (hz : Constraints z) :
    Nonempty (FinitePoissonLaw (pairState Compatible) z) := by
  apply (poisson_iff_pair_capacities Compatible compatible_symm compatible_triangle_free z hz.1).mpr
  exact pairMassesOfCutTests Compatible compatible_symm z hz.1 (cutTests_of_constraints z hz)

end

end UnifiedPSD.PentagonLaw
