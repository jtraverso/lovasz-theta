import GraphBlockLocality
import GraphBlockInduced

/-!
# Locality stated on the usual induced blocks

These endpoints combine the matrix-to-block extraction, categorical law
construction, endpoint compactness, and the proved removal of isolated
ambient vertices. The local graph in each conclusion is the induced graph
on the canonical block vertex set.
-/

namespace UnifiedPSD.GraphLocalityTheorems

open GraphAllocation GraphPairCapacity GraphPoweredRetention
open GraphBlockLocality GraphBlockInduced FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem heterogeneous_retention_iff_induced
    (r t : Finset V → ℝ) (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (ht₀ : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht₁ : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (blockMarginal G r t R)) ↔
      ∀ B ∈ blocks G Finset.univ, t B ≤ kappa (G.induce (B : Set V)) (r B) := by
  simpa only [kappa_blockGraph_eq_induce] using
    heterogeneous_retention_iff G r t hr ht₀ ht₁

theorem kappa_eq_min_induced_blocks (r : ℝ) (hr : 2 ≤ r)
    (hne : (blocks G (Finset.univ : Finset V)).Nonempty) :
    kappa G r = (blocks G Finset.univ).inf' hne
      (fun B => kappa (G.induce (B : Set V)) r) := by
  simpa only [kappa_blockGraph_eq_induce] using kappa_eq_min_blocks G r hr hne

end

end UnifiedPSD.GraphLocalityTheorems
