import GraphBlockGraphs
import EdgeLawTransport
import GraphPoweredRetention

/-!
# Powered matrix marginals under graph inclusion

The transport is applied to the actual matrix entries. Entries on edges
outside the smaller supporting graph vanish, so extending its law by zero
agrees with the powered image on the larger graph.
-/

namespace UnifiedPSD.GraphPoweredLawTransport

open GraphAllocation GraphPairCapacity GraphPoweredRetention
open EdgeLawTransport GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableRel G.Adj] in
theorem powered_extendByZero (hHG : H ≤ G) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation H R) (r t : ℝ) (hr : r ≠ 0) :
    extendByZero (subgraphEdgeEmbedding hHG)
        (fun e => t * poweredEdge H R r e) =
      (fun e => t * poweredEdge G R r e) := by
  classical
  funext e
  by_cases he : e.val ∈ H.edgeSet
  · let eH : H.edgeSet := ⟨e.val, he⟩
    have hh : subgraphEdgeEmbedding hHG eH = e := Subtype.ext rfl
    rw [← hh, extendByZero_apply]
    rfl
  · have hn : e ∉ Set.range (subgraphEdgeEmbedding hHG) := by
      rintro ⟨eH, hh⟩
      apply he
      rw [← hh]
      exact eH.property
    rw [extendByZero_eq_zero _ _ hn]
    have hnadj : ¬ H.Adj (edgeLeft G e) (edgeRight G e) := by
      intro hh
      apply he
      rw [← edge_rep G e]
      exact H.mem_edgeSet.mpr hh
    have hz := hR.2.2 _ _ (edge_ne G e) hnadj
    change 0 = t * |R (edgeLeft G e) (edgeRight G e)| ^ r
    rw [hz, abs_zero, Real.zero_rpow hr, mul_zero]

theorem poissonAdmissible_extend (hHG : H ≤ G) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation H R) (r t : ℝ) (hr : r ≠ 0)
    (h : PoissonAdmissible H (fun e => t * poweredEdge H R r e)) :
    PoissonAdmissible G (fun e => t * poweredEdge G R r e) := by
  obtain ⟨law⟩ := h
  have hh := mapGraphLaw hHG _ law
  rw [powered_extendByZero hHG R hR r t hr] at hh
  exact ⟨hh⟩

end

end UnifiedPSD.GraphPoweredLawTransport
