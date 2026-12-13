import GraphBlockExtraction
import GraphPoissonAllocation

/-!
# Canonical blocks as spanning graphs and unique edge ownership

A block is represented on the original vertex type with independent isolated
vertices outside it. This keeps the edge transport explicit while retaining
the usual supported correlation matrices on its vertex set.
-/

namespace UnifiedPSD.GraphBlockGraphs

open FiniteBlockDecomposition GraphAllocation GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def blockGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (blockGraph G S).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ S ∧ v ∈ S))

omit [Fintype V] [DecidableEq V] in
theorem blockGraph_le (G : SimpleGraph V) (S : Finset V) : blockGraph G S ≤ G :=
  fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
theorem supported_global_of_block (G : SimpleGraph V) (S : Finset V)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation (blockGraph G S) R) :
    SupportedCorrelation G R := by
  refine ⟨hR.1, hR.2.1, ?_⟩
  intro u v huv hn
  exact hR.2.2 u v huv (fun h => hn h.1)

omit [Fintype V] in
theorem supported_block_of_global (G : SimpleGraph V) (S : Finset V)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation G R)
    (hout : ∀ u v, u ≠ v → (u ∉ S ∨ v ∉ S) → R u v = 0) :
    SupportedCorrelation (blockGraph G S) R := by
  refine ⟨hR.1, hR.2.1, ?_⟩
  intro u v huv hn
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exact hR.2.2 u v huv (fun h => hn ⟨h, hu, hv⟩)
    · exact hout u v huv (Or.inr hv)
  · exact hout u v huv (Or.inl hu)

abbrev BlockIndex (G : SimpleGraph V) := ↥(blocks G (Finset.univ : Finset V))

def edgeOwner (G : SimpleGraph V) (e : G.edgeSet) : BlockIndex G :=
  ⟨Classical.choose (edge_exists_unique_block (Finset.mem_univ _) (Finset.mem_univ _)
      (edge_adj G e)),
    (Classical.choose_spec (edge_exists_unique_block (Finset.mem_univ _) (Finset.mem_univ _)
      (edge_adj G e))).1.1⟩

theorem edgeOwner_contains (G : SimpleGraph V) (e : G.edgeSet) :
    edgeLeft G e ∈ (edgeOwner G e).val ∧ edgeRight G e ∈ (edgeOwner G e).val :=
  (Classical.choose_spec (edge_exists_unique_block (Finset.mem_univ _) (Finset.mem_univ _)
    (edge_adj G e))).1.2

theorem edgeOwner_unique (G : SimpleGraph V) (e : G.edgeSet) (B : BlockIndex G)
    (hu : edgeLeft G e ∈ B.val) (hv : edgeRight G e ∈ B.val) : B = edgeOwner G e := by
  apply Subtype.ext
  exact (Classical.choose_spec (edge_exists_unique_block (Finset.mem_univ _)
    (Finset.mem_univ _) (edge_adj G e))).2 B.val ⟨B.property, hu, hv⟩

theorem not_owner_endpoint_outside (G : SimpleGraph V) (e : G.edgeSet)
    (B : BlockIndex G) (hne : B ≠ edgeOwner G e) :
    edgeLeft G e ∉ B.val ∨ edgeRight G e ∉ B.val := by
  by_cases hu : edgeLeft G e ∈ B.val
  · exact Or.inr (fun hv => hne (edgeOwner_unique G e B hu hv))
  · exact Or.inl hu

end

end UnifiedPSD.GraphBlockGraphs
