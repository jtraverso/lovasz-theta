import GraphCommonBlockModels
import GraphHomogeneousBlocks
import GraphBlockInduced

/-! The common class of Corollary 5.3: actual rational squared optimizers,
one homogeneous Poisson law at all sharp local factors, and the exact
product region. The separate algorithmic running-time obligation is not
asserted in this module. -/

namespace UnifiedPSD.GraphCommonBlockTheorem
open FiniteBlockDecomposition GraphBlockGraphs GraphBlockInduced
  GraphCommonBlockModels GraphRationalOptimizer GraphMatchingRank
  GraphHomogeneousBlocks GraphHomogeneousAllocation GraphPoweredRetention
  GraphBlockLocality GraphAllocation GraphPairCapacity

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Models := ∀ B : BlockIndex G, Model (G.induce (B.val : Set V))

def localFactor (models : Models G) (r : ℝ) (S : Finset V) : ℝ :=
  if h : S ∈ blocks G Finset.univ then (models ⟨S, h⟩).factor r else 1

theorem localFactor_eq_kappa (models : Models G) (r : ℝ) (hr : 2 ≤ r)
    (S : Finset V) (hS : S ∈ blocks G Finset.univ) :
    localFactor G models r S = kappa (blockGraph G S) r := by
  rw [localFactor, dite_eq_left hS, kappa_blockGraph_eq_induce G S]
  exact ((models ⟨S, hS⟩).kappa_eq_factor r hr).symm

theorem blocks_matchingNumber_le_two (models : Models G)
    (S : Finset V) (hS : S ∈ blocks G Finset.univ) :
    matchingNumber (blockGraph G S) ≤ 2 := by
  rw [← matchingNumber_eq_of_edge_surjective (inducedBlockEmbedding G S)
    (inducedBlockEmbedding_edges_surjective G S)]
  exact (models ⟨S, hS⟩).matchingNumber_le_two

theorem rational_squared_optimizers (models : Models G) : RationalOptimizers G := by
  apply rationalOptimizers_of_induced_blocks
  intro S hS
  exact (models ⟨S, hS⟩).rationalOptimizers

/-- The same global law has exact marginals, every Poisson test and every
homogeneous bound, with all block factors at their sharp endpoints. -/
theorem homogeneous_law_at_sharp_factors (models : Models G)
    (r : ℝ) (hr : 2 ≤ r) (R : Matrix V V ℝ) (hR : SupportedCorrelation G R) :
    HomogeneousPoissonAdmissible G
      (blockMarginal G (fun _ => r) (localFactor G models r) R) := by
  apply heterogeneous_homogeneous_of_rankTwo_blocks G _ _ (fun _ _ => hr)
    (blocks_matchingNumber_le_two G models) _ _ R hR
  · intro S hS
    rw [localFactor_eq_kappa G models r hr S hS]
    exact kappa_nonneg _ _
  · intro S hS
    rw [localFactor_eq_kappa G models r hr S hS]

/-- Exact product of the printed local intervals. All endpoint factors are
identified with the true block constants, hence are uniformly sharp. -/
theorem sharp_product_region (models : Models G) (r : ℝ) (hr : 2 ≤ r)
    (t : Finset V → ℝ)
    (ht0 : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht1 : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (blockMarginal G (fun _ => r) t R)) ↔
      ∀ B ∈ blocks G Finset.univ, t B ≤ localFactor G models r B := by
  rw [heterogeneous_retention_iff G _ t (fun _ _ => hr) ht0 ht1]
  constructor <;> intro h B hB
  · rw [localFactor_eq_kappa G models r hr B hB]
    exact h B hB
  · rw [← localFactor_eq_kappa G models r hr B hB]
    exact h B hB

/-- Every point in the full product region is realized by one law with
all homogeneous bounds, even when the exponent differs between blocks.
The matrix-to-block decomposition and local laws are constructed inside
the proof; neither is an additional hypothesis. -/
theorem heterogeneous_homogeneous_law (models : Models G)
    (r t : Finset V → ℝ)
    (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (ht0 : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht : ∀ B ∈ blocks G Finset.univ,
      t B ≤ localFactor G models (r B) B)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation G R) :
    HomogeneousPoissonAdmissible G (blockMarginal G r t R) := by
  apply heterogeneous_homogeneous_of_rankTwo_blocks G r t hr
    (blocks_matchingNumber_le_two G models) ht0 _ R hR
  intro B hB
  rw [← localFactor_eq_kappa G models (r B) (hr B hB) B hB]
  exact ht B hB

/-- Requiring one law to satisfy every homogeneous comparison does not
shrink the exact product of universally admissible block factors. This
includes its boundary and permits independent real exponents on blocks. -/
theorem heterogeneous_homogeneous_region (models : Models G)
    (r t : Finset V → ℝ)
    (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (ht0 : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht1 : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      HomogeneousPoissonAdmissible G (blockMarginal G r t R)) ↔
      ∀ B ∈ blocks G Finset.univ,
        t B ≤ localFactor G models (r B) B := by
  constructor
  · intro h B hB
    have hpoisson : ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
        PoissonAdmissible G (blockMarginal G r t R) := by
      intro R hR
      obtain ⟨law, _⟩ := h R hR
      exact ⟨law⟩
    have hlocal := (heterogeneous_retention_iff G r t hr ht0 ht1).mp hpoisson
    rw [localFactor_eq_kappa G models (r B) (hr B hB) B hB]
    exact hlocal B hB
  · intro h R hR
    exact heterogeneous_homogeneous_law G models r t hr ht0 h R hR

/-- Uniform-exponent form of the same exact region, including the
homogeneous assertion in Corollary 5.3 for all admissible factors. -/
theorem homogeneous_product_region (models : Models G) (r : ℝ) (hr : 2 ≤ r)
    (t : Finset V → ℝ)
    (ht0 : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht1 : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      HomogeneousPoissonAdmissible G (blockMarginal G (fun _ => r) t R)) ↔
      ∀ B ∈ blocks G Finset.univ, t B ≤ localFactor G models r B :=
  heterogeneous_homogeneous_region G models (fun _ => r) t (fun _ _ => hr) ht0 ht1

end
end UnifiedPSD.GraphCommonBlockTheorem
