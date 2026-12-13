import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Finite recursion on actual graph vertex separations

A cut is specified only by vertex sets and absent cross edges. Both children
are strictly smaller. Strong induction constructs a finite decomposition
tree for every finite vertex set; neither a tree nor local PSD matrices are
assumed as inputs. Identification of its nontrivial leaves with canonical
maximal graph blocks is a separate combinatorial statement.
-/

namespace UnifiedPSD.GraphCutTree

universe u
variable {V : Type u} [DecidableEq V]

structure VertexCut (G : SimpleGraph V) (S : Finset V) where
  vertex : V
  left : Finset V
  vertex_mem : vertex ∈ S
  left_subset : left ⊆ S
  vertex_not_left : vertex ∉ left
  left_nonempty : left.Nonempty
  right_nonempty : (S \ insert vertex left).Nonempty
  no_cross : ∀ u ∈ left, ∀ v ∈ S, v ≠ vertex → v ∉ left → ¬ G.Adj u v

namespace VertexCut

variable {G : SimpleGraph V} {S : Finset V} (cut : VertexCut G S)

def leftSet : Finset V := insert cut.vertex cut.left

def rightSet : Finset V := S \ cut.left

theorem leftSet_subset : cut.leftSet ⊆ S := by
  intro v hv
  rcases Finset.mem_insert.mp hv with h | h
  · simpa [h] using cut.vertex_mem
  · exact cut.left_subset h

theorem rightSet_subset : cut.rightSet ⊆ S :=
  Finset.sdiff_subset

theorem leftSet_card_lt : cut.leftSet.card < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨cut.leftSet_subset, ?_⟩
  intro heq
  obtain ⟨v, hv⟩ := cut.right_nonempty
  have hm := Finset.mem_sdiff.mp hv
  have hleft : v ∈ cut.leftSet := by rw [heq]; exact hm.1
  exact hm.2 hleft

theorem rightSet_card_lt : cut.rightSet.card < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨cut.rightSet_subset, ?_⟩
  intro heq
  obtain ⟨v, hv⟩ := cut.left_nonempty
  have hs := cut.left_subset hv
  have hright : v ∈ cut.rightSet := by rw [heq]; exact hs
  exact (Finset.mem_sdiff.mp hright).2 hv

end VertexCut

def CutIrreducible (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ Nonempty (VertexCut G S)

inductive CutTree (G : SimpleGraph V) : Finset V → Type u
  | leaf {S : Finset V} (irreducible : CutIrreducible G S) : CutTree G S
  | node {S : Finset V} (cut : VertexCut G S)
      (left : CutTree G cut.leftSet) (right : CutTree G cut.rightSet) : CutTree G S

/-- Every finite induced graph admits a finite tree of actual vertex cuts. -/
theorem exists_cutTree (G : SimpleGraph V) (S : Finset V) : Nonempty (CutTree G S) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hirr : CutIrreducible G S
  · exact ⟨CutTree.leaf hirr⟩
  · obtain ⟨cut⟩ : Nonempty (VertexCut G S) := not_not.mp hirr
    obtain ⟨left⟩ := ih cut.leftSet (Finset.ssubset_iff_subset_ne.mpr ⟨cut.leftSet_subset, by
      intro heq
      have hh := cut.leftSet_card_lt
      rw [heq] at hh
      exact Nat.lt_irrefl _ hh⟩)
    obtain ⟨right⟩ := ih cut.rightSet (Finset.ssubset_iff_subset_ne.mpr ⟨cut.rightSet_subset, by
      intro heq
      have hh := cut.rightSet_card_lt
      rw [heq] at hh
      exact Nat.lt_irrefl _ hh⟩)
    exact ⟨CutTree.node cut left right⟩

end UnifiedPSD.GraphCutTree
