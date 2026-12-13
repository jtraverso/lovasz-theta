import FiniteBlockDecomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Leaf elimination of the actual canonical block family

The decomposition at separators of order zero or one yields a leaf block
even with a prescribed root vertex. This supplies the block--vertex tree
organization needed by dynamic programming, rather than assuming it as
an additional graph hypothesis.
-/

namespace UnifiedPSD.BlockLeafElimination

open FiniteBlockDecomposition

variable {V : Type*} [DecidableEq V]

def boundary (A : Finset (Finset V)) (B R : Finset V) : Finset V :=
  B ∩ ((A.erase B).biUnion id ∪ R)

theorem boundary_transfer {A A' : Finset (Finset V)} {B L U R : Finset V}
    (hB : B ⊆ L) (_hA' : A' ⊆ A)
    (hout : ∀ C ∈ A, C ∉ A' → C ⊆ U)
    (hroot : ∀ v ∈ R, v ∈ L → v ∈ U) :
    boundary A B R ⊆ boundary A' B (L ∩ U) := by
  intro v hv
  obtain ⟨hvB,hvrest⟩ := Finset.mem_inter.mp hv
  refine Finset.mem_inter.mpr ⟨hvB,?_⟩
  rcases Finset.mem_union.mp hvrest with hother | hroot'
  · obtain ⟨C,hCA,hvC⟩ := Finset.mem_biUnion.mp hother
    have hc := Finset.mem_erase.mp hCA
    by_cases hC : C ∈ A'
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨C,Finset.mem_erase.mpr ⟨hc.1,hC⟩,hvC⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨hB hvB,hout C hc.2 hC hvC⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
      ⟨hB hvB,hroot v hroot' (hB hvB)⟩))

/-- At most one marked vertex lies outside the common boundary on at
most one side of a separation. -/
theorem root_side {L U R : Finset V} (hR : R.card ≤ 1) :
    (∀ v ∈ R, v ∈ L → v ∈ U) ∨ (∀ v ∈ R, v ∈ U → v ∈ L) := by
  classical
  by_cases h : ∀ v ∈ R, v ∈ L → v ∈ U
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨r,hr,hrL,hrU⟩ := h
    intro v hv hvU
    have he := (Finset.card_le_one.mp hR) v hv r hr
    subst v
    exact (hrU hvU).elim

/-- A nonempty family of nontrivial decomposition leaves has a leaf
whose attachment vertices, including an optional root, form a singleton
or the empty set. -/
theorem Decomposition.exists_leaf_boundary {G : SimpleGraph V} {S : Finset V}
    (tree : Decomposition G S) (A : Finset (Finset V))
    (hA : A ⊆ tree.leaves) (hne : A.Nonempty)
    (hsize : ∀ B ∈ A, 2 ≤ B.card) (R : Finset V) (hR : R.card ≤ 1) :
    ∃ B ∈ A, (boundary A B R).card ≤ 1 := by
  classical
  induction tree generalizing A R with
  | @leaf S hirr =>
    have hAS : A = {S} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨B,hB⟩ := hne
      have he : B = S := Finset.mem_singleton.mp (hA hB)
      refine ⟨he ▸ hB,?_⟩
      intro C hC
      exact Finset.mem_singleton.mp (hA hC)
    subst A
    refine ⟨S,by simp,?_⟩
    simpa [boundary] using (Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := R))).trans hR
  | node cut left right ihl ihr =>
    have hall (B : Finset V) (hB : B ∈ A) : B ∈ left.leaves ∨ B ∈ right.leaves :=
      Finset.mem_union.mp (hA hB)
    by_cases hleft : A ⊆ left.leaves
    · exact ihl A hleft hne hsize R hR
    · by_cases hright : A ⊆ right.leaves
      · exact ihr A hright hne hsize R hR
      · have hnleft : (A ∩ left.leaves).Nonempty := by
          obtain ⟨B,hBA,hBR⟩ := Finset.not_subset.mp hright
          exact ⟨B,Finset.mem_inter.mpr ⟨hBA,(hall B hBA).resolve_right hBR⟩⟩
        have hnright : (A ∩ right.leaves).Nonempty := by
          obtain ⟨B,hBA,hBL⟩ := Finset.not_subset.mp hleft
          exact ⟨B,Finset.mem_inter.mpr ⟨hBA,(hall B hBA).resolve_left hBL⟩⟩
        rcases root_side (L := cut.left) (U := cut.right) hR with hroot | hroot
        · obtain ⟨B,hB,hboundary⟩ := ihl (A ∩ left.leaves) Finset.inter_subset_right hnleft
            (fun C hC => hsize C (Finset.mem_inter.mp hC).1)
            (cut.left ∩ cut.right) cut.inter_small
          have hb := Finset.mem_inter.mp hB
          refine ⟨B,hb.1,le_trans (Finset.card_le_card ?_) hboundary⟩
          apply boundary_transfer (left.leaf_subset hb.2) Finset.inter_subset_left ?_ hroot
          intro C hC hn
          apply right.leaf_subset
          exact (hall C hC).resolve_left (fun hh => hn (Finset.mem_inter.mpr ⟨hC,hh⟩))
        · obtain ⟨B,hB,hboundary⟩ := ihr (A ∩ right.leaves) Finset.inter_subset_right hnright
            (fun C hC => hsize C (Finset.mem_inter.mp hC).1)
            (cut.right ∩ cut.left) (by simpa only [Finset.inter_comm] using cut.inter_small)
          have hb := Finset.mem_inter.mp hB
          refine ⟨B,hb.1,le_trans (Finset.card_le_card ?_) hboundary⟩
          apply boundary_transfer (right.leaf_subset hb.2) Finset.inter_subset_left ?_ hroot
          intro C hC hn
          apply left.leaf_subset
          exact (hall C hC).resolve_right (fun hh => hn (Finset.mem_inter.mpr ⟨hC,hh⟩))

/-- The actual maximal blocks have the leaf property for every remaining
subfamily, with any prescribed root vertex. -/
theorem blocks_have_leaf {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S) (hne : A.Nonempty)
    (R : Finset V) (hR : R.card ≤ 1) :
    ∃ B ∈ A, (boundary A B R).card ≤ 1 := by
  obtain ⟨tree⟩ := exists_decomposition G S
  apply Decomposition.exists_leaf_boundary tree A ?_ hne ?_ R hR
  · intro B hB
    exact tree.isBlock_mem_leaves (mem_blocks_iff.mp (hA hB))
  · intro B hB
    exact (mem_blocks_iff.mp (hA hB)).2.1

/-- An explicit finite order of leaf deletions. -/
inductive LeafOrder : Finset (Finset V) → Finset V → Type _
  | nil (R) : LeafOrder ∅ R
  | cons {A R} (B : Finset V) (hB : B ∈ A) (hb : (boundary A B R).card ≤ 1)
      (tail : LeafOrder (A.erase B) R) : LeafOrder A R

def LeafOrder.length : {A : Finset (Finset V)} → {R : Finset V} → LeafOrder A R → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ _ _ tail => tail.length + 1

theorem LeafOrder.length_eq_card {A : Finset (Finset V)} {R : Finset V}
    (order : LeafOrder A R) : order.length = A.card := by
  induction order with
  | nil => simp [LeafOrder.length]
  | cons B hB hb tail ih =>
    rw [LeafOrder.length,ih,Finset.card_erase_of_mem hB]
    have := Finset.card_pos.mpr ⟨B,hB⟩
    omega

theorem exists_leafOrder {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S)
    (R : Finset V) (hR : R.card ≤ 1) : Nonempty (LeafOrder A R) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he | hn
    · subst A
      exact ⟨.nil R⟩
    · obtain ⟨B,hB,hb⟩ := blocks_have_leaf A hA hn R hR
      obtain ⟨tail⟩ := ih (A.erase B) (Finset.erase_ssubset hB)
        ((Finset.erase_subset _ _).trans hA)
      exact ⟨.cons B hB hb tail⟩

end UnifiedPSD.BlockLeafElimination
