import GraphBlockGraphs
import EdgeLawTransport
import Mathlib.Data.Subtype

/-! # The canonical block edges partition the original graph edges -/

open scoped BigOperators

namespace UnifiedPSD.GraphBlockEdgePartition

open GraphBlockGraphs GraphPoissonAllocation FiniteBlockDecomposition EdgeLawTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def blockEdgeToGlobal (B : BlockIndex G) : (blockGraph G B.val).edgeSet ↪ G.edgeSet :=
  subgraphEdgeEmbedding (blockGraph_le G B.val)

def globalEdgeToBlock (e : G.edgeSet) :
    Σ B : BlockIndex G, (blockGraph G B.val).edgeSet :=
  ⟨edgeOwner G e, ⟨e.val, by
    rw [← edge_rep G e]
    exact (blockGraph G (edgeOwner G e).val).mem_edgeSet.mpr
      ⟨edge_adj G e, edgeOwner_contains G e⟩⟩⟩

omit [DecidableRel G.Adj] in
theorem owner_blockEdge (B : BlockIndex G) (e : (blockGraph G B.val).edgeSet) :
    edgeOwner G (blockEdgeToGlobal G B e) = B := by
  apply Eq.symm
  apply edgeOwner_unique G (blockEdgeToGlobal G B e) B
  · exact (edge_adj (blockGraph G B.val) e).2.1
  · exact (edge_adj (blockGraph G B.val) e).2.2

def blockEdgeEquiv : (Σ B : BlockIndex G, (blockGraph G B.val).edgeSet) ≃ G.edgeSet where
  toFun e := blockEdgeToGlobal G e.1 e.2
  invFun := globalEdgeToBlock G
  left_inv := by
    rintro ⟨B, e⟩
    have hB := owner_blockEdge G B e
    apply Sigma.ext hB
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change x ∈ (blockGraph G (edgeOwner G (blockEdgeToGlobal G B e)).val).edgeSet ↔
        x ∈ (blockGraph G B.val).edgeSet
      rw [hB])).mpr
    rfl
  right_inv := by
    intro e
    apply Subtype.ext
    rfl

theorem sum_block_edges {A : Type*} [AddCommMonoid A] (f : G.edgeSet → A) :
    (∑ B : BlockIndex G, ∑ e : (blockGraph G B.val).edgeSet,
      f (blockEdgeToGlobal G B e)) = ∑ e : G.edgeSet, f e := by
  have h := (blockEdgeEquiv G).sum_comp f
  rw [Fintype.sum_sigma] at h
  exact h

omit [DecidableRel G.Adj] in
theorem localEdge_nonempty (B : BlockIndex G) : Nonempty (blockGraph G B.val).edgeSet := by
  have hB := mem_blocks_iff.mp B.property
  obtain ⟨u, hu, v, hv, hadj⟩ := irreducible_has_edge hB.2.2.1 hB.2.1
  exact ⟨⟨s(u, v), (blockGraph G B.val).mem_edgeSet.mpr ⟨hadj, hu, hv⟩⟩⟩

omit [DecidableRel G.Adj] in
theorem edgeOwner_surjective : Function.Surjective (edgeOwner G) := by
  intro B
  obtain ⟨e⟩ := localEdge_nonempty G B
  exact ⟨blockEdgeToGlobal G B e, owner_blockEdge G B e⟩

theorem blocks_card_le_edges : Fintype.card (BlockIndex G) ≤ Fintype.card G.edgeSet :=
  Fintype.card_le_of_surjective (edgeOwner G) (edgeOwner_surjective G)

theorem blocks_finset_card_le_edges :
    (blocks G Finset.univ).card ≤ Fintype.card G.edgeSet := by
  simpa only [Fintype.card_coe] using blocks_card_le_edges G

end

end UnifiedPSD.GraphBlockEdgePartition
