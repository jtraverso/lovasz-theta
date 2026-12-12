import BlockConnectivityFormula
import GraphBlockGraphs

namespace UnifiedPSD.BlockConnectivityFormula

variable {V : Type*} [DecidableEq V]

section Global

variable [Fintype V] (G : SimpleGraph V)

open GraphBlockGraphs GraphPoissonAllocation

theorem edgeOwner_eq_connectivity (e : G.edgeSet) :
    (edgeOwner G e).val = edgeBlockSet G Finset.univ (edgeLeft G e) (edgeRight G e) := by
  have he := edgeOwner_contains G e
  exact (edgeBlockSet_eq (edgeOwner G e).property (edge_adj G e) he.1 he.2).symm

end Global

end UnifiedPSD.BlockConnectivityFormula
