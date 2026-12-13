import GeneralPairCapacity
import BipartiteCapacity
import GraphPairCapacity

/-! # An exact cut criterion for the finite pair-capacity problem

A matrix from the doubled bipartite network is symmetrized. This gives the
actual symmetric pair masses, with exact caps and incidence budgets. Thus the
cut tests below imply existence, rather than presupposing an LP solution.
-/

open scoped BigOperators

namespace UnifiedPSD.PairCapacityCuts

open GeneralPairCapacity BipartiteCapacity

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]
variable (C : E → E → Prop) [DecidableRel C]

def pairCap (z : E → ℝ) (i j : E) : ℝ := if C i j then 2 * z i * z j else 0

omit [Fintype E] [DecidableEq E] in
theorem pairCap_nonneg (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) (i j : E) :
    0 ≤ pairCap C z i j := by
  unfold pairCap
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j)
  · exact le_rfl

omit [Fintype E] [DecidableEq E] in
theorem pairCap_symm (hs : ∀ i j, C i j → C j i) (z : E → ℝ) (i j : E) :
    pairCap C z i j = pairCap C z j i := by
  have hc : C i j ↔ C j i := ⟨hs i j, hs j i⟩
  unfold pairCap
  simp only [hc]
  split_ifs <;> ring

def CutTests (z : E → ℝ) : Prop :=
  ∀ A B : Finset E,
    2 * ((∑ i, z i) - 1) ≤ (∑ i ∈ Aᶜ, z i) + (∑ j ∈ B, z j) +
      ∑ i ∈ A, ∑ j ∈ Bᶜ, pairCap C z i j

/-- Symmetrization preserves all capacities and budgets and preserves total
mass, so the doubled network supplies the pair-mass feasibility witness. -/
theorem pairMassesOfCutTests (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) (ht : CutTests C z) :
    Nonempty (FeasiblePairMasses C z) := by
  classical
  obtain ⟨q, hq0, hqc, hrow, hcol, htot⟩ := exists_matrix_of_cuts
    z z (pairCap C z) hz hz (pairCap_nonneg C z hz) (2 * ((∑ i, z i) - 1)) ht
  refine ⟨
    { q := fun i j => (q i j + q j i) / 2
      symmetric := ?_
      supported := ?_
      nonneg := ?_
      cap := ?_
      incidence := ?_
      total := ?_ }⟩
  · intro i j
    ring
  · intro i j hij
    have hji : ¬ C j i := fun h => hij (hs j i h)
    have h1 := hqc i j
    have h2 := hqc j i
    simp only [pairCap, hij, hji, ite_false] at h1 h2
    have he1 : q i j = 0 := le_antisymm h1 (hq0 i j)
    have he2 : q j i = 0 := le_antisymm h2 (hq0 j i)
    rw [he1, he2]
    norm_num
  · intro i j
    exact div_nonneg (add_nonneg (hq0 i j) (hq0 j i)) (by norm_num)
  · intro i j
    have h1 := hqc i j
    have h2 := hqc j i
    rw [← pairCap_symm C hs z i j] at h2
    have hcap : pairCap C z i j ≤ 2 * z i * z j := by
      unfold pairCap
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j)
    linarith
  · intro i
    unfold rowMass
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [hrow i, hcol i]
  · unfold totalOrderedMass
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hcomm : (∑ i, ∑ j, q j i) = ∑ i, ∑ j, q i j := Finset.sum_comm
    rw [hcomm]
    linarith

theorem cutTests_of_pairMasses (z : E → ℝ) (m : FeasiblePairMasses C z) :
    CutTests C z := by
  intro A B
  have hqc : ∀ i j, m.q i j ≤ pairCap C z i j := by
    intro i j
    by_cases h : C i j
    · simpa only [pairCap, h, ite_true] using m.cap i j
    · simp only [pairCap, h, ite_false, m.supported i j h, le_refl]
  have hcol : ∀ j, (∑ i, m.q i j) ≤ z j := by
    intro j
    simp_rw [m.symmetric _ j]
    exact m.incidence j
  have hb := matrix_cut_bound z z (pairCap C z) m.q m.nonneg hqc m.incidence hcol A B
  have ht := m.total
  unfold totalOrderedMass at ht
  linarith

/-- Exact cut characterization of the original pair-mass LP, for any finite
symmetric compatibility relation. No triangle-free assumption is needed here. -/
theorem pair_capacities_iff_cutTests (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonempty (FeasiblePairMasses C z) ↔ CutTests C z := by
  constructor
  · rintro ⟨m⟩
    exact cutTests_of_pairMasses C z m
  · intro ht
    exact pairMassesOfCutTests C hs z hz ht

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The exact cut test produces a law on the actual graph's matchings. -/
theorem graph_poisson_iff_cutTests (hnu : GraphPairCapacity.matchingNumber G ≤ 2)
    (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e) :
    GraphPairCapacity.PoissonAdmissible G z ↔
      CutTests (GraphPairCapacity.EdgeCompatible G) z := by
  rw [GraphPairCapacity.graph_poisson_iff_pair_capacities G hnu z hz]
  exact pair_capacities_iff_cutTests (GraphPairCapacity.EdgeCompatible G)
    (fun _ _ h => GraphPairCapacity.edgeCompatible_symm G h) z hz

end

end UnifiedPSD.PairCapacityCuts
