import MatchingStateReduction
import GraphSelectedValue

/-! # Matchings on selected vertex sets and their spanning graphs -/

open scoped BigOperators

namespace UnifiedPSD.MatchingSelectedTransport

open GraphPairCapacity GraphReciprocal GraphBlockGraphs EdgeLawTransport
  MatchingStateReduction GraphSelectedValue

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def promote (S : Finset V) (M : MatchingState (blockGraph G S)) : MatchingState G :=
  ⟨M.val.map (subgraphEdgeEmbedding (blockGraph_le G S)), by
    intro e he f hf hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
    exact M.property hi hj (fun he => hne (congrArg _ he))⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem blockEdge_vertices (S : Finset V) (e : (blockGraph G S).edgeSet) :
    e.val.toFinset ⊆ S := by
  have hadj : (blockGraph G S).Adj (edgeLeft (blockGraph G S) e) (edgeRight (blockGraph G S) e) := by
    apply (blockGraph G S).mem_edgeSet.mp
    rw [edge_rep]
    exact e.property
  intro v hv
  rw [edge_toFinset] at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hadj.2.1
  · exact Finset.mem_singleton.mp hv ▸ hadj.2.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem promote_endpoints (S : Finset V) (M : MatchingState (blockGraph G S)) :
    endpoints G (promote G S M) ⊆ S := by
  intro v hv
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
  exact blockEdge_vertices G S i hve

omit [Fintype V] [DecidableRel G.Adj] [LinearOrder K] [IsStrictOrderedRing K] in
theorem promote_value (w : G.edgeSet → K) (S : Finset V)
    (M : MatchingState (blockGraph G S)) :
    matchingValue G w (promote G S M) =
      matchingValue (blockGraph G S)
        (fun e => w (subgraphEdgeEmbedding (blockGraph_le G S) e)) M := by
  simp [matchingValue, promote]

def restrict (S : Finset V) (M : MatchingState G) : MatchingState (blockGraph G S) :=
  ⟨restrictState (subgraphEdgeEmbedding (blockGraph_le G S)) M.val, by
    intro e he f hf hne
    exact M.property ((mem_restrictState _ _ _).mp he) ((mem_restrictState _ _ _).mp hf)
      (fun h => hne ((subgraphEdgeEmbedding (blockGraph_le G S)).injective h))⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem selected_edge_in_range (S : Finset V) (M : MatchingState G)
    (hM : endpoints G M ⊆ S) (e : G.edgeSet) (he : e ∈ M.val) :
    e ∈ Set.range (subgraphEdgeEmbedding (blockGraph_le G S)) := by
  have hl : edgeLeft G e ∈ S := hM (Finset.mem_biUnion.mpr
    ⟨e, he, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e.val)⟩)
  have hr : edgeRight G e ∈ S := hM (Finset.mem_biUnion.mpr
    ⟨e, he, Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e.val)⟩)
  have he' : e.val ∈ (blockGraph G S).edgeSet := by
    rw [← edge_rep G e]
    exact ⟨by
      apply G.mem_edgeSet.mp
      rw [edge_rep]
      exact e.property, hl, hr⟩
  exact ⟨⟨e.val, he'⟩, rfl⟩

theorem promote_restrict (S : Finset V) (M : MatchingState G) (hM : endpoints G M ⊆ S) :
    promote G S (restrict G S M) = M := by
  apply Subtype.ext
  change (restrictState (subgraphEdgeEmbedding (blockGraph_le G S)) M.val).map
    (subgraphEdgeEmbedding (blockGraph_le G S)) = M.val
  rw [map_restrictState]
  exact Finset.filter_eq_self.mpr (selected_edge_in_range G S M hM)

omit [IsStrictOrderedRing K] in
/-- The matching problem on the selected spanning graph is exactly the
ambient matching problem restricted to the selected vertex set. -/
theorem matchingOptimum_selected (w : G.edgeSet → K) (S : Finset V) :
    matchingOptimum (blockGraph G S)
      (fun e => w (subgraphEdgeEmbedding (blockGraph_le G S) e)) Finset.univ =
      matchingOptimum G w S := by
  apply le_antisymm
  · obtain ⟨M, _, he⟩ := matchingOptimum_attained (blockGraph G S)
      (fun e => w (subgraphEdgeEmbedding (blockGraph_le G S) e)) Finset.univ
    rw [he, ← promote_value]
    exact matchingValue_le_optimum G w S (promote G S M) (promote_endpoints G S M)
  · obtain ⟨M, hM, he⟩ := matchingOptimum_attained G w S
    rw [he, ← promote_restrict G S M hM, promote_value]
    exact matchingValue_le_optimum (blockGraph G S) _ Finset.univ (restrict G S M)
      (Finset.subset_univ _)

end

end UnifiedPSD.MatchingSelectedTransport
