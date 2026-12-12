import GraphPentagon
import GraphK2m
import GraphFullThreshold

/-! # Exact full-retention thresholds of the pentagon and width-two graphs -/

namespace UnifiedPSD.GraphExactFamilyThresholds

open GraphPoweredRetention GraphFullThreshold

noncomputable section

/-- The pentagon's full-retention threshold is the lower endpoint two. -/
theorem pentagon_threshold : fullRetentionThreshold (SimpleGraph.cycleGraph 5) = 2 := by
  have hleast : IsLeast (fullRetentionExponents (SimpleGraph.cycleGraph 5)) (2 : ℝ) := by
    refine ⟨⟨le_rfl, GraphPentagon.kappa_cycleGraph_five 2 le_rfl⟩, ?_⟩
    intro r hr
    exact hr.1
  simpa using threshold_eq_of_isLeast (SimpleGraph.cycleGraph 5) hleast

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Equality of the actual curves on the defining exponent domain gives
equality of the extended thresholds, including infinite values. -/
theorem threshold_eq_of_curves (hcurve : ∀ r : ℝ, 2 ≤ r → kappa G r = kappa H r) :
    fullRetentionThreshold G = fullRetentionThreshold H := by
  have he : fullRetentionExponents G = fullRetentionExponents H := by
    ext r
    constructor
    · rintro ⟨hr, hk⟩
      exact ⟨hr, (hcurve r hr).symm.trans hk⟩
    · rintro ⟨hr, hk⟩
      exact ⟨hr, (hcurve r hr).trans hk⟩
  simp only [fullRetentionThreshold, he]

variable (I : Type*) [Fintype I] [DecidableEq I] [Nontrivial I]

/-- The second threshold conclusion of Proposition 4.8, on Mathlib's
canonical finite complete bipartite graph. -/
theorem width_two_threshold :
    fullRetentionThreshold (completeBipartiteGraph (Fin 2) I) =
      fullRetentionThreshold (SimpleGraph.cycleGraph 4) :=
  threshold_eq_of_curves (GraphK2m.kappa_completeBipartite_fin_two I)

end

end UnifiedPSD.GraphExactFamilyThresholds
