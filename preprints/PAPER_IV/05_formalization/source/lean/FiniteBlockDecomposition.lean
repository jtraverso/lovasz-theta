import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Finite graph decomposition at separators of order at most one

The tree is extracted from a graph and a finite vertex set by strict-subset
induction. A separator records only finite sets and absent cross edges; it
does not assume a PSD decomposition or a probability law. The nontrivial
leaves are characterized as maximal induced vertex sets admitting no such
separator, the block convention including bridges.
-/

namespace UnifiedPSD.FiniteBlockDecomposition

universe u

variable {V : Type u} [DecidableEq V]

structure Separation (G : SimpleGraph V) (S : Finset V) where
  left : Finset V
  right : Finset V
  left_strict : left ⊂ S
  right_strict : right ⊂ S
  union_eq : left ∪ right = S
  inter_small : (left ∩ right).card ≤ 1
  no_cross : ∀ u ∈ left, u ∉ right → ∀ v ∈ right, v ∉ left → ¬ G.Adj u v

namespace Separation

variable {G : SimpleGraph V} {S : Finset V} (cut : Separation G S)

theorem left_subset : cut.left ⊆ S := cut.left_strict.1

theorem right_subset : cut.right ⊆ S := cut.right_strict.1

theorem left_card_lt : cut.left.card < S.card := Finset.card_lt_card cut.left_strict

theorem right_card_lt : cut.right.card < S.card := Finset.card_lt_card cut.right_strict

theorem mem_left_or_right {v : V} (hv : v ∈ S) : v ∈ cut.left ∨ v ∈ cut.right := by
  rw [← cut.union_eq] at hv
  exact Finset.mem_union.mp hv

theorem separator_cases : cut.left ∩ cut.right = ∅ ∨
    ∃ c : V, cut.left ∩ cut.right = {c} := by
  rcases (cut.left ∩ cut.right).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · exact Or.inl he
  · right
    refine ⟨c, Finset.ext fun v => ?_⟩
    constructor
    · intro hv
      exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp cut.inter_small) v hv c hc)
    · intro hv
      simpa only [Finset.mem_singleton.mp hv] using hc

/-- Every edge is wholly contained in one of the two sides. -/
theorem edge_side {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    (u ∈ cut.left ∧ v ∈ cut.left) ∨ (u ∈ cut.right ∧ v ∈ cut.right) := by
  by_cases hul : u ∈ cut.left
  · by_cases hvl : v ∈ cut.left
    · exact Or.inl ⟨hul, hvl⟩
    · have hvr := (cut.mem_left_or_right hv).resolve_left hvl
      by_cases hur : u ∈ cut.right
      · exact Or.inr ⟨hur, hvr⟩
      · exact (cut.no_cross u hul hur v hvr hvl hadj).elim
  · have hur := (cut.mem_left_or_right hu).resolve_left hul
    by_cases hvr : v ∈ cut.right
    · exact Or.inr ⟨hur, hvr⟩
    · have hvl := (cut.mem_left_or_right hv).resolve_right hvr
      exact (cut.no_cross v hvl hvr u hur hul hadj.symm).elim

/-- Restricting a separator to a set meeting both exclusive sides is again
a genuine smaller separator, with no graph-theoretic conclusion assumed. -/
def restrict (T : Finset V) (hTS : T ⊆ S)
    (hl : ¬ T ⊆ cut.left) (hr : ¬ T ⊆ cut.right) : Separation G T where
  left := T ∩ cut.left
  right := T ∩ cut.right
  left_strict := by
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro h
    exact hl (fun v hv => (Finset.mem_inter.mp (h hv)).2)
  right_strict := by
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro h
    exact hr (fun v hv => (Finset.mem_inter.mp (h hv)).2)
  union_eq := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
    · intro hv
      rcases cut.mem_left_or_right (hTS hv) with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hv, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hv, h⟩))
  inter_small := by
    apply le_trans (Finset.card_le_card ?_) cut.inter_small
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hl, hr⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hl).2, (Finset.mem_inter.mp hr).2⟩
  no_cross := by
    intro u hu hun v hv hvn
    have huT := (Finset.mem_inter.mp hu).1
    have huL := (Finset.mem_inter.mp hu).2
    have hvT := (Finset.mem_inter.mp hv).1
    have hvR := (Finset.mem_inter.mp hv).2
    exact cut.no_cross u huL
      (fun hur => hun (Finset.mem_inter.mpr ⟨huT, hur⟩)) v hvR
      (fun hvl => hvn (Finset.mem_inter.mpr ⟨hvT, hvl⟩))

end Separation

def Irreducible (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ Nonempty (Separation G S)

/-- An irreducible induced set cannot straddle a separator of order <= 1. -/
theorem irreducible_subset_side {G : SimpleGraph V} {S T : Finset V}
    (cut : Separation G S) (hT : Irreducible G T) (hTS : T ⊆ S) :
    T ⊆ cut.left ∨ T ⊆ cut.right := by
  classical
  by_cases hl : T ⊆ cut.left
  · exact Or.inl hl
  · right
    by_contra hr
    exact hT ⟨cut.restrict T hTS hl hr⟩

inductive Decomposition (G : SimpleGraph V) : Finset V → Type u
  | leaf {S : Finset V} (irreducible : Irreducible G S) : Decomposition G S
  | node {S : Finset V} (cut : Separation G S)
      (left : Decomposition G cut.left) (right : Decomposition G cut.right) :
      Decomposition G S

/-- Every finite induced graph has a finite decomposition tree. -/
theorem exists_decomposition (G : SimpleGraph V) (S : Finset V) :
    Nonempty (Decomposition G S) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases h : Irreducible G S
  · exact ⟨Decomposition.leaf h⟩
  · obtain ⟨cut⟩ : Nonempty (Separation G S) := not_not.mp h
    obtain ⟨left⟩ := ih cut.left cut.left_strict
    obtain ⟨right⟩ := ih cut.right cut.right_strict
    exact ⟨Decomposition.node cut left right⟩

namespace Decomposition

variable {G : SimpleGraph V}

def leaves : {S : Finset V} → Decomposition G S → Finset (Finset V)
  | S, .leaf _ => {S}
  | _, .node _ left right => left.leaves ∪ right.leaves

theorem leaf_subset {S B : Finset V} (tree : Decomposition G S)
    (hB : B ∈ tree.leaves) : B ⊆ S := by
  induction tree generalizing B with
  | leaf h =>
    have he : B = _ := Finset.mem_singleton.mp hB
    simpa only [he] using Finset.Subset.refl B
  | node cut left right ihl ihr =>
    rcases Finset.mem_union.mp hB with h | h
    · exact (ihl h).trans cut.left_subset
    · exact (ihr h).trans cut.right_subset

theorem leaf_irreducible {S B : Finset V} (tree : Decomposition G S)
    (hB : B ∈ tree.leaves) : Irreducible G B := by
  induction tree generalizing B with
  | leaf h =>
    have he : B = _ := Finset.mem_singleton.mp hB
    simpa only [he] using h
  | node cut left right ihl ihr =>
    rcases Finset.mem_union.mp hB with h | h
    · exact ihl h
    · exact ihr h

/-- The leaves cover every input vertex, including isolated vertices. -/
theorem mem_leaf_of_mem {S : Finset V} (tree : Decomposition G S)
    {v : V} (hv : v ∈ S) : ∃ B ∈ tree.leaves, v ∈ B := by
  induction tree with
  | leaf h => exact ⟨_, Finset.mem_singleton_self _, hv⟩
  | node cut left right ihl ihr =>
    rcases cut.mem_left_or_right hv with hl | hr
    · obtain ⟨B, hB, hvB⟩ := ihl hl
      exact ⟨B, Finset.mem_union.mpr (Or.inl hB), hvB⟩
    · obtain ⟨B, hB, hvB⟩ := ihr hr
      exact ⟨B, Finset.mem_union.mpr (Or.inr hB), hvB⟩

theorem mem_input_iff_mem_leaf {S : Finset V} (tree : Decomposition G S)
    {v : V} : v ∈ S ↔ ∃ B ∈ tree.leaves, v ∈ B := by
  exact ⟨tree.mem_leaf_of_mem,
    fun ⟨B, hB, hvB⟩ => tree.leaf_subset hB hvB⟩

/-- Every irreducible induced set occurs inside a leaf. -/
theorem irreducible_subset_leaf {S T : Finset V} (tree : Decomposition G S)
    (hT : Irreducible G T) (hTS : T ⊆ S) :
    ∃ B ∈ tree.leaves, T ⊆ B := by
  induction tree with
  | leaf h => exact ⟨_, Finset.mem_singleton_self _, hTS⟩
  | node cut left right ihl ihr =>
    rcases irreducible_subset_side cut hT hTS with hl | hr
    · obtain ⟨B, hB, hTB⟩ := ihl hl
      exact ⟨B, Finset.mem_union.mpr (Or.inl hB), hTB⟩
    · obtain ⟨B, hB, hTB⟩ := ihr hr
      exact ⟨B, Finset.mem_union.mpr (Or.inr hB), hTB⟩

/-- Distinct leaves overlap in at most one vertex. -/
theorem leaves_inter_small {S B C : Finset V} (tree : Decomposition G S)
    (hB : B ∈ tree.leaves) (hC : C ∈ tree.leaves) (hne : B ≠ C) :
    (B ∩ C).card ≤ 1 := by
  induction tree generalizing B C with
  | leaf h =>
    exact (hne ((Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hC).symm)).elim
  | node cut left right ihl ihr =>
    rcases Finset.mem_union.mp hB with hBl | hBr
    · rcases Finset.mem_union.mp hC with hCl | hCr
      · exact ihl hBl hCl hne
      · apply le_trans (Finset.card_le_card ?_) cut.inter_small
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvB, hvC⟩
        exact Finset.mem_inter.mpr ⟨left.leaf_subset hBl hvB, right.leaf_subset hCr hvC⟩
    · rcases Finset.mem_union.mp hC with hCl | hCr
      · rw [Finset.inter_comm]
        apply le_trans (Finset.card_le_card ?_) cut.inter_small
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvC, hvB⟩
        exact Finset.mem_inter.mpr ⟨left.leaf_subset hCl hvC, right.leaf_subset hBr hvB⟩
      · exact ihr hBr hCr hne

end Decomposition

/-- The standard separator characterization of nontrivial induced blocks:
maximal vertex sets of order at least two with no separator of order 0 or 1.
In particular, a bridge has a two-vertex block. -/
def IsBlock (G : SimpleGraph V) (S B : Finset V) : Prop :=
  B ⊆ S ∧ 2 ≤ B.card ∧ Irreducible G B ∧
    ∀ T : Finset V, B ⊆ T → T ⊆ S → Irreducible G T → T = B

namespace Decomposition

variable {G : SimpleGraph V}

theorem leaf_isBlock {S B : Finset V} (tree : Decomposition G S)
    (hB : B ∈ tree.leaves) (hcard : 2 ≤ B.card) : IsBlock G S B := by
  refine ⟨tree.leaf_subset hB, hcard, tree.leaf_irreducible hB, ?_⟩
  intro T hBT hTS hT
  obtain ⟨C, hC, hTC⟩ := tree.irreducible_subset_leaf hT hTS
  have hBC : B ⊆ C := hBT.trans hTC
  have he : B = C := by
    by_contra hne
    have hs := tree.leaves_inter_small hB hC hne
    rw [Finset.inter_eq_left.mpr hBC] at hs
    exact (by omega : ¬ (2 ≤ B.card ∧ B.card ≤ 1)) ⟨hcard, hs⟩
  exact Finset.Subset.antisymm (he ▸ hTC) hBT

theorem isBlock_mem_leaves {S B : Finset V} (tree : Decomposition G S)
    (hB : IsBlock G S B) : B ∈ tree.leaves := by
  obtain ⟨C, hC, hBC⟩ := tree.irreducible_subset_leaf hB.2.2.1 hB.1
  have he := hB.2.2.2 C hBC (tree.leaf_subset hC) (tree.leaf_irreducible hC)
  simpa only [he] using hC

/-- Nontrivial leaves are exactly the canonical blocks, independently of
which separators were chosen during extraction. -/
theorem leaf_iff_isBlock {S B : Finset V} (tree : Decomposition G S) :
    (B ∈ tree.leaves ∧ 2 ≤ B.card) ↔ IsBlock G S B := by
  exact ⟨fun h => tree.leaf_isBlock h.1 h.2,
    fun h => ⟨tree.isBlock_mem_leaves h, h.2.1⟩⟩

end Decomposition

/-- The endpoints of an edge cannot be separated without leaving both on
one side, so every edge is an irreducible two-vertex set. -/
theorem edge_irreducible {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    Irreducible G {u, v} := by
  rintro ⟨cut⟩
  rcases cut.edge_side (by simp) (by simp) hadj with hl | hr
  · exact cut.left_strict.2 (by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hl)
  · exact cut.right_strict.2 (by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hr)

/-- The family of nontrivial graph blocks is finite and canonical. -/
noncomputable def blocks (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (IsBlock G S)

theorem mem_blocks_iff {G : SimpleGraph V} {S B : Finset V} :
    B ∈ blocks G S ↔ IsBlock G S B := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩

namespace Decomposition

variable {G : SimpleGraph V}

/-- The nontrivial leaf family is independent of every separator choice. -/
theorem filtered_leaves_eq_blocks {S : Finset V} (tree : Decomposition G S) :
    tree.leaves.filter (fun B => 2 ≤ B.card) = blocks G S := by
  classical
  ext B
  rw [Finset.mem_filter, mem_blocks_iff]
  exact tree.leaf_iff_isBlock

end Decomposition

theorem blocks_inter_small {G : SimpleGraph V} {S B C : Finset V}
    (hB : B ∈ blocks G S) (hC : C ∈ blocks G S) (hne : B ≠ C) :
    (B ∩ C).card ≤ 1 := by
  obtain ⟨tree⟩ := exists_decomposition G S
  exact tree.leaves_inter_small
    (tree.isBlock_mem_leaves (mem_blocks_iff.mp hB))
    (tree.isBlock_mem_leaves (mem_blocks_iff.mp hC)) hne

/-- Every edge of the induced graph belongs to exactly one canonical block.
The assertion includes bridges and is vacuous for an edgeless graph. -/
theorem edge_exists_unique_block {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    ∃! B : Finset V, B ∈ blocks G S ∧ u ∈ B ∧ v ∈ B := by
  classical
  obtain ⟨tree⟩ := exists_decomposition G S
  have hpairS : ({u, v} : Finset V) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hu hv
  obtain ⟨B, hB, hpairB⟩ := tree.irreducible_subset_leaf (edge_irreducible hadj) hpairS
  have hcard : 2 ≤ B.card := by
    simpa [hadj.ne] using Finset.card_le_card hpairB
  have hBb := mem_blocks_iff.mpr (tree.leaf_isBlock hB hcard)
  have huB : u ∈ B := hpairB (by simp)
  have hvB : v ∈ B := hpairB (by simp)
  refine ⟨B, ⟨hBb, huB, hvB⟩, ?_⟩
  intro C hC
  by_contra hne
  have hsmall := blocks_inter_small hBb hC.1 (Ne.symm hne)
  have hpairBC : ({u, v} : Finset V) ⊆ B ∩ C := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_inter]
    exact ⟨⟨huB, hC.2.1⟩, ⟨hvB, hC.2.2⟩⟩
  have hlarge : 2 ≤ (B ∩ C).card := by
    simpa [hadj.ne] using Finset.card_le_card hpairBC
  omega

/-- A nontrivial irreducible induced graph contains an edge. -/
theorem irreducible_has_edge {G : SimpleGraph V} {S : Finset V}
    (hS : Irreducible G S) (hcard : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  classical
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  apply hS
  refine ⟨{
    left := {u}
    right := S.erase u
    left_strict := ?_
    right_strict := ?_
    union_eq := ?_
    inter_small := ?_
    no_cross := ?_
  }⟩
  · refine ⟨by simpa only [Finset.singleton_subset_iff] using hu, ?_⟩
    intro hs
    have hh := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hh
    omega
  · refine ⟨Finset.erase_subset u S, ?_⟩
    intro hs
    have hh := hs hu
    simp at hh
  · simp [Finset.singleton_union, Finset.insert_erase hu]
  · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)
  · intro a ha han b hb hbn
    have he : a = u := Finset.mem_singleton.mp ha
    subst a
    exact h u hu b (Finset.mem_of_mem_erase hb)

/-- There are no nontrivial blocks exactly when there are no edges. -/
theorem blocks_eq_empty_iff {G : SimpleGraph V} {S : Finset V} :
    blocks G S = ∅ ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv hadj
    obtain ⟨B, hB, _⟩ := edge_exists_unique_block hu hv hadj
    simpa [h] using hB.1
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    have hb := mem_blocks_iff.mp hB
    obtain ⟨u, hu, v, hv, hadj⟩ := irreducible_has_edge hb.2.2.1 hb.2.1
    exact h u (hb.1 hu) v (hb.1 hv) hadj

end UnifiedPSD.FiniteBlockDecomposition
