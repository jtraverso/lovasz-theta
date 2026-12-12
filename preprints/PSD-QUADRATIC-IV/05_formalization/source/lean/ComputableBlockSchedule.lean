import ComputableBlockEnumeration
import BlockAllocationDP
import Mathlib.Combinatorics.Colex

/-!
# Executable leaf schedules for the computed canonical block family

Every choice in the algorithm is a minimum of an explicitly generated
finite set. Existence proofs justify those minima but supply no executable
oracle. The recursion deletes one computed block per step. This is a
constructive preprocessing theorem, not a machine-time theorem.
-/

namespace UnifiedPSD.ComputableBlockSchedule

open FiniteBlockDecomposition BlockLeafElimination BlockAllocationDP
open ComputableBlockEnumeration

variable {V : Type*} [LinearOrder V]

/-- Enumerate all remaining leaves, then choose the first in colex order. -/
def firstLeaf {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S) (hne : A.Nonempty) :
    {B : Finset V // B ∈ A ∧ (boundary A B ∅).card ≤ 1} := by
  let L := (A.filter (fun B => (boundary A B ∅).card ≤ 1)).image toColex
  have hL : L.Nonempty := by
    obtain ⟨B,hB,hb⟩ := blocks_have_leaf A hA hne ∅ (by simp)
    exact ⟨toColex B,Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hb⟩,rfl⟩⟩
  refine ⟨ofColex (L.min' hL),?_⟩
  have hm := L.min'_mem hL
  obtain ⟨B,hB,hEq⟩ := Finset.mem_image.mp hm
  simpa only [← hEq,ofColex_toColex] using Finset.mem_filter.mp hB

/-- Choose the unique boundary vertex, or the least block vertex if the
remaining block is isolated. -/
def firstParent {A : Finset (Finset V)} (B : Finset V) (hB : B.Nonempty)
    (hb : (boundary A B ∅).card ≤ 1) :
    {p : V // p ∈ B ∧ boundary A B ∅ ⊆ {p}} := by
  by_cases hboundary : (boundary A B ∅).Nonempty
  · let p := (boundary A B ∅).min' hboundary
    have hp := (boundary A B ∅).min'_mem hboundary
    refine ⟨p,(Finset.mem_inter.mp hp).1,?_⟩
    intro v hv
    exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hb) v hv p hp)
  · refine ⟨B.min' hB,B.min'_mem hB,?_⟩
    have he : boundary A B ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hboundary
    simp only [he,Finset.empty_subset]

/-- A real executable schedule, with neither a block-tree input nor a
choice of a leaf as a supplied oracle. -/
def computeSchedule {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S) : Schedule A :=
  if hne : A.Nonempty then
    let chosen := firstLeaf A hA hne
    let B := chosen.val
    have hB : B.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (mem_blocks_iff.mp (hA chosen.property.1)).2.1)
    let parent := firstParent B hB chosen.property.2
    .cons B parent.val chosen.property.1 parent.property.1 parent.property.2
      (computeSchedule (A.erase B) ((Finset.erase_subset B A).trans hA))
  else
    (Finset.not_nonempty_iff_eq_empty.mp hne).symm ▸ Schedule.nil
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem chosen.property.1

theorem computeSchedule_length {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S) :
    (computeSchedule A hA).length = A.card :=
  Schedule.length_eq_card _

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Preprocessing begins with the adjacency input and computes its blocks. -/
def scheduleFromGraph (S : Finset V) : Schedule (computedBlocks G S) :=
  computeSchedule (computedBlocks G S) (by rw [computedBlocks_eq])

theorem scheduleFromGraph_length (S : Finset V) :
    (scheduleFromGraph G S).length = (blocks G S).card := by
  rw [← computedBlocks_eq G S]
  exact Schedule.length_eq_card _

end UnifiedPSD.ComputableBlockSchedule
