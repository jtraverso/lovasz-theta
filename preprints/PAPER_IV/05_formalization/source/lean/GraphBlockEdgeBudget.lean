import GraphBlockEdgePartition
import BookStructure

/-! # Concrete edge budgets for the canonical graph blocks -/

open scoped BigOperators
namespace UnifiedPSD.GraphBlockEdgeBudget
open GraphBlockGraphs GraphBlockEdgePartition FiniteBlockDecomposition
open ChordalBookStructure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem book_vertices_card_le_twice_edges {B : Finset V} {a b : V}
    (hbook : BookOn G B a b) :
    B.card ≤ 2 * Fintype.card (blockGraph G B).edgeSet := by
  classical
  have hcover : B ⊆ Finset.univ.biUnion (fun e : (blockGraph G B).edgeSet => e.val.toFinset) := by
    intro v hv
    by_cases h : v = a
    · subst v
      refine Finset.mem_biUnion.mpr ⟨⟨s(a,b),
        (blockGraph G B).mem_edgeSet.mpr ⟨hbook.hubs_adj,hbook.first_mem,hbook.second_mem⟩⟩,
        Finset.mem_univ _,?_⟩
      simp
    · refine Finset.mem_biUnion.mpr ⟨⟨s(a,v),
        (blockGraph G B).mem_edgeSet.mpr ⟨hbook.first_adj hv (fun he => h he.symm),hbook.first_mem,hv⟩⟩,
        Finset.mem_univ _,?_⟩
      simp
  calc
    B.card ≤ (Finset.univ.biUnion (fun e : (blockGraph G B).edgeSet => e.val.toFinset)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ e : (blockGraph G B).edgeSet,e.val.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e : (blockGraph G B).edgeSet,2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * Fintype.card (blockGraph G B).edgeSet := by simp [Nat.mul_comm]

theorem sum_card_block_edges :
    (∑ B : BlockIndex G,Fintype.card (blockGraph G B.val).edgeSet) = Fintype.card G.edgeSet := by
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
    sum_block_edges G (fun _ => (1 : ℕ))

theorem subset_edge_budget (A : Finset (BlockIndex G)) :
    (∑ B ∈ A,Fintype.card (blockGraph G B.val).edgeSet) ≤ Fintype.card G.edgeSet := by
  rw [← sum_card_block_edges G]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem book_edgeFinset {B : Finset V} {a b : V}
    (hbook : BookOn G B a b) :
    (blockGraph G B).edgeFinset =
      insert s(a,b) (((B \ {a,b}).image (fun v => s(a,v))) ∪
        ((B \ {a,b}).image (fun v => s(b,v)))) := by
  classical
  let L := B \ {a,b}
  have hfirst (v : V) (hv : v ∈ B) (hne : a ≠ v) :
      s(a,v) ∈ insert s(a,b) (L.image (fun x => s(a,x)) ∪ L.image (fun x => s(b,x))) := by
    by_cases hb : v = b
    · subst v; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨v,?_,rfl⟩
      refine Finset.mem_sdiff.mpr ⟨hv,?_⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton] using not_or_intro hne.symm hb
  have hsecond (v : V) (hv : v ∈ B) (hne : b ≠ v) :
      s(b,v) ∈ insert s(a,b) (L.image (fun x => s(a,x)) ∪ L.image (fun x => s(b,x))) := by
    by_cases ha : v = a
    · subst v; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨v,?_,rfl⟩
      refine Finset.mem_sdiff.mpr ⟨hv,?_⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton] using not_or_intro ha hne.symm
  apply Finset.Subset.antisymm
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨huv,hu,hv⟩ := (blockGraph G B).mem_edgeSet.mp
        ((blockGraph G B).mem_edgeFinset.mp he)
      obtain ⟨hne,ha | hb | ha | hb⟩ := (hbook.adj_iff u hu v hv).mp huv
      · subst u; exact hfirst v hv hne
      · subst u; exact hsecond v hv hne
      · subst v
        rw [Sym2.eq_swap (a := u) (b := a)]
        exact hfirst u hu hne.symm
      · subst v
        rw [Sym2.eq_swap (a := u) (b := b)]
        exact hsecond u hu hne.symm
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (blockGraph G B).mem_edgeFinset.mpr
        ((blockGraph G B).mem_edgeSet.mpr ⟨hbook.hubs_adj,hbook.first_mem,hbook.second_mem⟩)
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
        have hvB := (Finset.mem_sdiff.mp hv).1
        have hva : a ≠ v := by
          intro heq; subst v; simpa using (Finset.mem_sdiff.mp hv).2
        exact (blockGraph G B).mem_edgeFinset.mpr
          ((blockGraph G B).mem_edgeSet.mpr ⟨hbook.first_adj hvB hva,hbook.first_mem,hvB⟩)
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
        have hvB := (Finset.mem_sdiff.mp hv).1
        have hvb : b ≠ v := by
          intro heq; subst v; simpa using (Finset.mem_sdiff.mp hv).2
        exact (blockGraph G B).mem_edgeFinset.mpr
          ((blockGraph G B).mem_edgeSet.mpr ⟨hbook.swap.first_adj hvB hvb,hbook.second_mem,hvB⟩)

/-- A book with no leaves is the single edge; the same formula covers it. -/
theorem book_edges_card {B : Finset V} {a b : V}
    (hbook : BookOn G B a b) :
    Fintype.card (blockGraph G B).edgeSet = 2 * (B \ {a,b}).card + 1 := by
  classical
  let L := B \ {a,b}
  have hne (v : V) (hv : v ∈ L) : v ≠ a ∧ v ≠ b := by
    simpa only [L,Finset.mem_insert,Finset.mem_singleton,not_or] using
      (Finset.mem_sdiff.mp hv).2
  have hinj (c : V) : Function.Injective (fun v : V => s(c,v)) := by
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact h.2
    · exact h.2.trans h.1
  have hd : Disjoint (L.image (fun v => s(a,v))) (L.image (fun v => s(b,v))) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hf
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hbook.hubs_ne h.1.symm
    · exact (hne x hx).2 h.1.symm
  have hc : s(a,b) ∉ L.image (fun v => s(a,v)) ∪ L.image (fun v => s(b,v)) := by
    intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp he
      exact (hne x hx).2 (hinj a heq)
    · obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp he
      have heq' : s(b,x) = s(b,a) := heq.trans Sym2.eq_swap
      exact (hne x hx).1 (hinj b heq')
  rw [← SimpleGraph.edgeFinset_card,book_edgeFinset G hbook]
  change (insert s(a,b) (L.image (fun v => s(a,v)) ∪ L.image (fun v => s(b,v)))).card = _
  rw [Finset.card_insert_of_notMem hc,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (hinj a),Finset.card_image_of_injective _ (hinj b)]
  dsimp [L]
  omega

end UnifiedPSD.GraphBlockEdgeBudget
