import VertexInseparability

/-!
# An edge determines its block by vertex-deletion connectivity

For an edge ab, its canonical block consists exactly of vertices
inseparable from both a and b. The test involves ordinary connectivity
and connectivity after deletion of one vertex. The equality below is
proved from the separator decomposition, not used as its definition.
-/

namespace UnifiedPSD.BlockConnectivityFormula

open FiniteBlockDecomposition VertexInseparability

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem triple_in_leaf {S : Finset V} (tree : Decomposition G S)
    {a b v : V} (hab : G.Adj a b)
    (hav : Inseparable G S a v) (hbv : Inseparable G S b v) :
    ∃ B ∈ tree.leaves,a ∈ B ∧ b ∈ B ∧ v ∈ B := by
  induction tree generalizing a b v with
  | leaf h =>
    exact ⟨_,Finset.mem_singleton_self _,hav.left_mem,hbv.left_mem,hav.right_mem⟩
  | node cut left right ihl ihr =>
    rcases cut.edge_side hav.left_mem hbv.left_mem hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hv := edge_third_same_left cut hab ha hb hav hbv
      obtain ⟨B,hB,haB,hbB,hvB⟩ := ihl hab (hav.in_left cut ha hv) (hbv.in_left cut hb hv)
      exact ⟨B,Finset.mem_union_left _ hB,haB,hbB,hvB⟩
    · have hv := edge_third_same_left (swapped cut) hab ha hb hav hbv
      obtain ⟨B,hB,haB,hbB,hvB⟩ := ihr hab (hav.in_left (swapped cut) ha hv)
        (hbv.in_left (swapped cut) hb hv)
      exact ⟨B,Finset.mem_union_right _ hB,haB,hbB,hvB⟩

theorem mem_block_iff_inseparable_ends {S B : Finset V}
    (hB : B ∈ blocks G S) {a b : V} (hab : G.Adj a b)
    (ha : a ∈ B) (hb : b ∈ B) (v : V) :
    v ∈ B ↔ Inseparable G S a v ∧ Inseparable G S b v := by
  have hbdata := mem_blocks_iff.mp hB
  constructor
  · intro hv
    exact ⟨(inseparable_of_irreducible hbdata.2.2.1 ha hv).mono hbdata.1,
      (inseparable_of_irreducible hbdata.2.2.1 hb hv).mono hbdata.1⟩
  · rintro ⟨hav,hbv⟩
    obtain ⟨tree⟩ := exists_decomposition G S
    obtain ⟨C,hC,haC,hbC,hvC⟩ := triple_in_leaf tree hab hav hbv
    have hcard : 2 ≤ C.card := by
      have hh : ({a,b} : Finset V) ⊆ C :=
        Finset.insert_subset_iff.mpr ⟨haC,Finset.singleton_subset_iff.mpr hbC⟩
      simpa [hab.ne] using Finset.card_le_card hh
    have hCB : C ∈ blocks G S := mem_blocks_iff.mpr (tree.leaf_isBlock hC hcard)
    obtain ⟨D,_,hunique⟩ := edge_exists_unique_block (hbdata.1 ha) (hbdata.1 hb) hab
    have he : C = B := (hunique C ⟨hCB,haC,hbC⟩).trans (hunique B ⟨hB,ha,hb⟩).symm
    simpa only [he] using hvC

noncomputable def edgeBlockSet (G : SimpleGraph V) (S : Finset V) (a b : V) : Finset V := by
  classical
  exact S.filter (fun v => Inseparable G S a v ∧ Inseparable G S b v)

/-- Literal block-identification formula. The endpoints themselves pass
the connectivity test, including for a bridge block. -/
theorem edgeBlockSet_eq {S B : Finset V} (hB : B ∈ blocks G S)
    {a b : V} (hab : G.Adj a b) (ha : a ∈ B) (hb : b ∈ B) :
    edgeBlockSet G S a b = B := by
  classical
  ext v
  rw [edgeBlockSet,Finset.mem_filter]
  constructor
  · intro hv
    exact (mem_block_iff_inseparable_ends hB hab ha hb v).mpr hv.2
  · intro hv
    exact ⟨(mem_blocks_iff.mp hB).1 hv,
      (mem_block_iff_inseparable_ends hB hab ha hb v).mp hv⟩


end UnifiedPSD.BlockConnectivityFormula
