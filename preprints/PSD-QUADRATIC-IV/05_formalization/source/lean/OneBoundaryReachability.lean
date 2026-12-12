import FiniteBlockConnectivity

/-!
# Restricting connectivity to a side with at most one boundary vertex

A walk that leaves such a side can return only at the same boundary.
The proof uses reachability directly and therefore does not assume a
simple path or an unproved block-cut-tree representation.
-/

namespace UnifiedPSD.OneBoundaryReachability

open FiniteBlockDecomposition

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private theorem reachable_preserves {W : Type*} {H : SimpleGraph W}
    (P : W → Prop) (hstep : ∀ u v,H.Adj u v → P u → P v)
    {u v : W} (h : H.Reachable u v) : P u → P v := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact id
  | @cons x y z hadj rest ih => exact fun hx => ih (hstep x y hadj hx)

/-- Restrict ambient reachability when every edge leaving L uses one
of at most one specified boundary vertices K. -/
theorem reachable_restrict {S L K : Finset V}
    (hLS : L ⊆ S) (hKL : K ⊆ L) (hK : K.card ≤ 1)
    (hboundary : ∀ x ∈ L,∀ y ∈ S,y ∉ L → G.Adj x y → x ∈ K)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L)
    (h : (G.induce (S : Set V)).Reachable ⟨u,hLS hu⟩ ⟨v,hLS hv⟩) :
    (G.induce (L : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  let inside (x : V) : Prop :=
    ∃ hx : x ∈ L,(G.induce (L : Set V)).Reachable ⟨u,hu⟩ ⟨x,hx⟩
  let P (x : {x // x ∈ (S : Set V)}) : Prop :=
    inside x.val ∨ (x.val ∉ L ∧ ∃ c,c ∈ K ∧ inside c)
  have hstep : ∀ a b,(G.induce (S : Set V)).Adj a b → P a → P b := by
    intro a b hab ha
    rcases ha with ⟨haL,har⟩ | ⟨haL,c,hcK,hcr⟩
    · by_cases hbL : b.val ∈ L
      · exact Or.inl ⟨hbL,har.trans (show (G.induce (L : Set V)).Adj
          ⟨a.val,haL⟩ ⟨b.val,hbL⟩ from hab).reachable⟩
      · have haK := hboundary a.val haL b.val b.property hbL hab
        exact Or.inr ⟨hbL,a.val,haK,hKL haK,har⟩
    · by_cases hbL : b.val ∈ L
      · have hbK := hboundary b.val hbL a.val a.property haL hab.symm
        have hcb : c = b.val := (Finset.card_le_one.mp hK) c hcK b.val hbK
        apply Or.inl
        simpa only [hcb] using hcr
      · exact Or.inr ⟨hbL,c,hcK,hcr⟩
  have hvP := reachable_preserves P hstep h (Or.inl ⟨hu,SimpleGraph.Reachable.rfl⟩)
  rcases hvP with ⟨_,hreach⟩ | ⟨hvn,_⟩
  · exact hreach
  · exact (hvn hv).elim

theorem Separation.reachable_left {S : Finset V} (cut : Separation G S)
    {u v : V} (hu : u ∈ cut.left) (hv : v ∈ cut.left)
    (h : (G.induce (S : Set V)).Reachable ⟨u,cut.left_subset hu⟩ ⟨v,cut.left_subset hv⟩) :
    (G.induce (cut.left : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  apply reachable_restrict cut.left_subset Finset.inter_subset_left cut.inter_small ?_ hu hv h
  intro x hx y hy hyn hadj
  have hyR := (cut.mem_left_or_right hy).resolve_left hyn
  refine Finset.mem_inter.mpr ⟨hx,?_⟩
  by_contra hxn
  exact cut.no_cross x hx hxn y hyR hyn hadj

theorem Separation.reachable_left_erase {S : Finset V} (cut : Separation G S)
    (c : V) {u v : V} (hu : u ∈ cut.left.erase c) (hv : v ∈ cut.left.erase c)
    (h : (G.induce ((S.erase c : Finset V) : Set V)).Reachable
      ⟨u,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
        cut.left_subset (Finset.mem_erase.mp hu).2⟩⟩
      ⟨v,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
        cut.left_subset (Finset.mem_erase.mp hv).2⟩⟩) :
    (G.induce ((cut.left.erase c : Finset V) : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  have hLS : cut.left.erase c ⊆ S.erase c := Finset.erase_subset_erase c cut.left_subset
  have hKL : (cut.left ∩ cut.right).erase c ⊆ cut.left.erase c :=
    Finset.erase_subset_erase c Finset.inter_subset_left
  have hK : ((cut.left ∩ cut.right).erase c).card ≤ 1 :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans cut.inter_small
  apply reachable_restrict hLS hKL hK ?_ hu hv h
  intro x hx y hy hyn hadj
  obtain ⟨hxc,hxL⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyc,hyS⟩ := Finset.mem_erase.mp hy
  have hynL : y ∉ cut.left := fun hyL => hyn (Finset.mem_erase.mpr ⟨hyc,hyL⟩)
  have hyR := (cut.mem_left_or_right hyS).resolve_left hynL
  refine Finset.mem_erase.mpr ⟨hxc,Finset.mem_inter.mpr ⟨hxL,?_⟩⟩
  by_contra hxnR
  exact cut.no_cross x hxL hxnR y hyR hynL hadj

end UnifiedPSD.OneBoundaryReachability
