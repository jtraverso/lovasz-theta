import ChordalDirac
import FiniteBlockConnectivity

/-!
# Removing simplicial vertices from an irreducible induced graph

The separator arguments use the ordinary cycle-and-chord definition of
chordality supplied by `ChordalDirac`. No elimination ordering is assumed.
-/

namespace UnifiedPSD.ChordalSeparators

open FiniteBlockDecomposition

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A clique cannot meet the two exclusive sides of a separation. -/
theorem clique_subset_side {S N : Finset V} (cut : Separation G S)
    (hNS : N ⊆ S) (hN : G.IsClique (N : Set V)) :
    N ⊆ cut.left ∨ N ⊆ cut.right := by
  classical
  by_cases hl : N ⊆ cut.left
  · exact Or.inl hl
  · right
    by_contra hr
    obtain ⟨u, huN, huL⟩ := Finset.not_subset.mp hl
    obtain ⟨v, hvN, hvR⟩ := Finset.not_subset.mp hr
    have huR := (cut.mem_left_or_right (hNS huN)).resolve_left huL
    have hvL := (cut.mem_left_or_right (hNS hvN)).resolve_right hvR
    have huv : v ≠ u := by intro he; subst v; exact huL hvL
    exact cut.no_cross v hvL hvR u huR huL (hN hvN huN huv)

/-- Add a vertex to a side containing all its neighbors. -/
def extend_left {S : Finset V} {v : V} (hv : v ∈ S)
    (cut : Separation G (S.erase v))
    (hn : ∀ w ∈ S, G.Adj v w → w ∈ cut.left) : Separation G S where
  left := insert v cut.left
  right := cut.right
  left_strict := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨hv,
      cut.left_subset.trans (Finset.erase_subset _ _)⟩, ?_⟩
    intro hs
    apply cut.left_strict.2
    intro w hw
    exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hw))).resolve_left
      (Finset.mem_erase.mp hw).1
  right_strict := by
    refine ⟨cut.right_subset.trans (Finset.erase_subset _ _), ?_⟩
    intro hs
    exact Finset.notMem_erase v S (cut.right_subset (hs hv))
  union_eq := by
    rw [Finset.insert_union, cut.union_eq, Finset.insert_erase hv]
  inter_small := by
    have hvr : v ∉ cut.right := fun h => Finset.notMem_erase v S (cut.right_subset h)
    simpa [Finset.insert_inter_of_notMem hvr] using cut.inter_small
  no_cross := by
    intro a ha han b hb hbn hab
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      exact hbn (Finset.mem_insert_of_mem (hn b
        (Finset.mem_of_mem_erase (cut.right_subset hb)) hab))
    · exact cut.no_cross a ha han b hb
        (fun h => hbn (Finset.mem_insert_of_mem h)) hab

def Separation.swap {S : Finset V} (cut : Separation G S) : Separation G S where
  left := cut.right
  right := cut.left
  left_strict := cut.right_strict
  right_strict := cut.left_strict
  union_eq := by rw [Finset.union_comm]; exact cut.union_eq
  inter_small := by rw [Finset.inter_comm]; exact cut.inter_small
  no_cross := by
    intro u hu hun v hv hvn hadj
    exact cut.no_cross v hv hvn u hu hun hadj.symm

/-- Deletion of a simplicial vertex preserves the absence of separators
of order at most one. This includes the bridge convention. -/
theorem irreducible_erase_simplicial {S : Finset V} {v : V}
    (hS : Irreducible G S) (hv : v ∈ S)
    (hsimp : ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    Irreducible G (S.erase v) := by
  classical
  rintro ⟨cut⟩
  let N := S.filter (G.Adj v)
  have hNT : N ⊆ S.erase v := by
    intro w hw
    have hh := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hh.2.ne.symm, hh.1⟩
  have hcl : G.IsClique (N : Set V) := by
    intro a ha b hb hab
    have hha := Finset.mem_filter.mp ha
    have hhb := Finset.mem_filter.mp hb
    exact hsimp a hha.1 b hhb.1 hha.2 hhb.2 hab
  rcases clique_subset_side cut hNT hcl with hl | hr
  · exact hS ⟨extend_left hv cut (fun w hw hadj => hl (Finset.mem_filter.mpr ⟨hw, hadj⟩))⟩
  · exact hS ⟨extend_left hv (Separation.swap cut)
      (fun w hw hadj => hr (Finset.mem_filter.mpr ⟨hw, hadj⟩))⟩

/-- A vertex in an irreducible graph with at least three vertices has
at least two neighbors within the graph. -/
theorem two_le_neighbors [DecidableRel G.Adj] {S : Finset V} (hS : Irreducible G S)
    (hcard : 3 ≤ S.card) {v : V} (hv : v ∈ S) :
    2 ≤ (S.filter (G.Adj v)).card := by
  classical
  let N := S.filter (G.Adj v)
  by_contra h
  have hN : N.card ≤ 1 := by dsimp [N]; omega
  have hvN : v ∉ N := by simp [N]
  have hNS : N ⊆ S := Finset.filter_subset _ _
  let cut : Separation G S := {
    left := insert v N
    right := S.erase v
    left_strict := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.insert_subset_iff.mpr ⟨hv, hNS⟩, ?_⟩
      intro he
      have hc : (insert v N).card ≤ 2 := by simp [Finset.card_insert_of_notMem hvN]; omega
      rw [he] at hc
      omega
    right_strict := Finset.erase_ssubset hv
    union_eq := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((he | hn) | hw)
        · simpa [he] using hv
        · exact hNS hn
        · exact hw.2
      · intro hw
        by_cases he : w = v
        · exact Or.inl (Or.inl he)
        · exact Or.inr ⟨he, hw⟩
    inter_small := by
      apply le_trans (Finset.card_le_card ?_) hN
      intro w hw
      have hh := Finset.mem_inter.mp hw
      exact (Finset.mem_insert.mp hh.1).resolve_left (Finset.mem_erase.mp hh.2).1
    no_cross := by
      intro a ha han b hb hbn hab
      have haS := Finset.insert_subset_iff.mpr ⟨hv, hNS⟩ ha
      have hav : a = v := by
        by_contra hh
        exact han (Finset.mem_erase.mpr ⟨hh, haS⟩)
      subst a
      exact hbn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_erase hb, hab⟩))
  }
  exact hS ⟨cut⟩

end UnifiedPSD.ChordalSeparators
