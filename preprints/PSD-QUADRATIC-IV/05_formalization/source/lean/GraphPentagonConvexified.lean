import GraphPentagon
import GraphMatchingPolytopeBridge

/-! # The explicit convexified-pentagon obstruction in Appendix D.2 -/

open scoped BigOperators

namespace UnifiedPSD.GraphPentagonConvexified

open PentagonPSD GraphPentagon GraphPairCapacity GraphMatchingPolytopeBridge
  GraphPoweredRetention GraphTriangleFreeOracle GeneralPairCapacity PoissonRankTwo

noncomputable section

def outerMatching : MatchingState pentagon :=
  ⟨{edgeLabel 0, edgeLabel 2}, by
    intro e he f hf hef
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact False.elim (hef rfl)
    · exact (edgeLabel_compatible 0 2).mpr (by decide)
    · exact (edgeLabel_compatible 2 0).mpr (by decide)
    · exact False.elim (hef rfl)⟩

def middleMatching : MatchingState pentagon :=
  ⟨{edgeLabel 1}, by simp [IsMatching]⟩

def badVector : pentagon.edgeSet → ℝ :=
  (1 / 4 : ℝ) • incidence pentagon outerMatching +
    (3 / 4 : ℝ) • incidence pentagon middleMatching

theorem badVector_value (i : Fin 5) :
    badVector (edgeLabel i) = ![1 / 4, 3 / 4, 1 / 4, 0, 0] i := by
  have hinj : Function.Injective edgeLabel := edgeLabel_injective
  fin_cases i <;>
    norm_num [badVector, incidence, outerMatching, middleMatching, hinj.eq_iff]

/-- The obstruction is a literal convex combination of two matching
incidence vectors, and hence lies in every positive-power convexified image. -/
theorem badVector_mem_convexified (r : ℝ) (hr : 0 < r) :
    badVector ∈ convexHull ℝ (poweredImage pentagon r) := by
  have hmatch (M : MatchingState pentagon) : incidence pentagon M ∈ poweredImage pentagon r := by
    rw [poweredImage_eq_paperII]
    exact PSDEdmonds.matchingVectors_subset_powerVectors pentagon r hr
      (incidence_mem_matchingVectors pentagon M)
  exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (hmatch outerMatching))
    (subset_convexHull ℝ _ (hmatch middleMatching))
    (by norm_num) (by norm_num) (by norm_num)

private theorem path_union_bound (law : FinitePoissonLaw
    (fun s : MatchingState pentagon => s.val) badVector) :
    badVector (edgeLabel 0) + badVector (edgeLabel 1) + badVector (edgeLabel 2) -
      jointMass (fun s : MatchingState pentagon => s.val) law.weight (edgeLabel 0) (edgeLabel 2) ≤ 1 := by
  have h01 : edgeLabel 0 ≠ edgeLabel 1 := fun he => (by decide : (0 : Fin 5) ≠ 1) (edgeLabel_injective he)
  have h12 : edgeLabel 1 ≠ edgeLabel 2 := fun he => (by decide : (1 : Fin 5) ≠ 2) (edgeLabel_injective he)
  have hconf01 : ¬ EdgeCompatible pentagon (edgeLabel 0) (edgeLabel 1) := by decide
  have hconf12 : ¬ EdgeCompatible pentagon (edgeLabel 1) (edgeLabel 2) := by decide
  have hp (s : MatchingState pentagon) :
      (if edgeLabel 0 ∈ s.val then law.weight s else 0) +
      (if edgeLabel 1 ∈ s.val then law.weight s else 0) +
      (if edgeLabel 2 ∈ s.val then law.weight s else 0) -
      (if edgeLabel 0 ∈ s.val ∧ edgeLabel 2 ∈ s.val then law.weight s else 0) ≤ law.weight s := by
    have hn01 : ¬(edgeLabel 0 ∈ s.val ∧ edgeLabel 1 ∈ s.val) :=
      fun h => hconf01 (s.property h.1 h.2 h01)
    have hn12 : ¬(edgeLabel 1 ∈ s.val ∧ edgeLabel 2 ∈ s.val) :=
      fun h => hconf12 (s.property h.1 h.2 h12)
    by_cases h0 : edgeLabel 0 ∈ s.val <;> by_cases h1 : edgeLabel 1 ∈ s.val <;>
      by_cases h2 : edgeLabel 2 ∈ s.val <;> simp_all [law.nonneg s]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hp s)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, law.marginal, law.normalized] at hs
  exact hs

/-- Full retention fails on the convexified domain although it holds on
the raw PSD image. No numerical optimization is used. -/
theorem badVector_not_poisson : ¬ PoissonAdmissible pentagon badVector := by
  rintro ⟨law⟩
  have hne : edgeLabel 0 ≠ edgeLabel 2 := fun he =>
    (by decide : (0 : Fin 5) ≠ 2) (edgeLabel_injective he)
  have hcap := finiteLaw_jointMass_le (fun s : MatchingState pentagon => s.val) badVector law hne
  have hlower := path_union_bound law
  rw [badVector_value 0, badVector_value 1, badVector_value 2] at hlower
  rw [badVector_value 0, badVector_value 2] at hcap
  norm_num at hcap hlower
  linarith

theorem convexified_not_full (r : ℝ) (hr : 0 < r) :
    ¬ ∀ x ∈ convexHull ℝ (poweredImage pentagon r), PoissonAdmissible pentagon x :=
  fun h => badVector_not_poisson (h badVector (badVector_mem_convexified r hr))

end

end UnifiedPSD.GraphPentagonConvexified
