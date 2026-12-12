import GraphMatchingStateBridge
import GraphC4Polytope
import C4StrictCurve

/-! The powered convexified square domain. The graph-independent matching
state equivalence is imported from GraphMatchingStateBridge. -/

namespace UnifiedPSD.GraphMatchingPolytopeBridge
open GraphPairCapacity GraphPoweredRetention
noncomputable section

attribute [local irreducible] convexHull poweredImage

theorem square_powered_hull (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (poweredImage GraphC4.square r) = GraphC4Polytope.matchingPolytope := by
  have hi : incidence GraphC4.square = GraphC4Polytope.incidence := by
    funext s e
    by_cases he : e ∈ s.val <;> simp [incidence, GraphC4Polytope.incidence, he]
  unfold GraphC4Polytope.matchingPolytope
  exact (triangleFree_powered_hull GraphC4.square C4StrictCurve.square_triangleFree r hr).trans
    (congrArg (fun f => convexHull ℝ (Set.range f)) hi)

/-- The convexified retention constant stays 7/8 for every r >= 2. -/
theorem square_convexified_retention (r : ℝ) (hr : 2 ≤ r) :
    GraphRetention.retentionConstant GraphC4.square (convexHull ℝ (poweredImage GraphC4.square r)) = 7 / 8 := by
  rw [square_powered_hull r hr]
  exact GraphC4Polytope.polytope_retentionConstant

end
end UnifiedPSD.GraphMatchingPolytopeBridge
