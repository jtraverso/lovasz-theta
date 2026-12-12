import RankTwoSquareClassification
import GraphK2m
import GraphPentagon

/-!
# Classification and exact constants for triangle-free rank-two blocks

The classification produces actual graph isomorphisms.  The complete
bipartite branch has a two-element hub side and at least two leaves.
-/

namespace UnifiedPSD.RankTwoGraphStructure

open GraphPairCapacity GraphPoweredRetention FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
def hubMap (a b : V) : Bool ⊕ {z : V // z ≠ a ∧ z ≠ b} → V
  | .inl false => a
  | .inl true => b
  | .inr z => z.val

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem hubMap_bijective {a b : V} (hab : a ≠ b) :
    Function.Bijective (hubMap a b) := by
  constructor
  · intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => cases i <;> cases j <;> simp_all [hubMap]
      | inr y =>
        cases i <;> simp only [hubMap] at he
        · exact False.elim (y.property.1 he.symm)
        · exact False.elim (y.property.2 he.symm)
    | inr x =>
      cases y with
      | inl j =>
        cases j <;> simp only [hubMap] at he
        · exact False.elim (x.property.1 he)
        · exact False.elim (x.property.2 he)
      | inr y => exact congrArg Sum.inr (Subtype.ext he)
  · intro z
    by_cases ha : z = a
    · exact ⟨.inl false, ha.symm⟩
    by_cases hb : z = b
    · exact ⟨.inl true, hb.symm⟩
    exact ⟨.inr ⟨z, ha, hb⟩, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem hubMap_adj (htri : G.CliqueFree 3) {a b : V} (hh : TwoHubs G a b)
    (x y : Bool ⊕ {z : V // z ≠ a ∧ z ≠ b}) :
    G.Adj (hubMap a b x) (hubMap a b y) ↔
      (completeBipartiteGraph Bool {z : V // z ≠ a ∧ z ≠ b}).Adj x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      cases i <;> cases j <;>
        simp [hubMap, completeBipartiteGraph_adj, hh.2.1, G.adj_comm b a]
    | inr y =>
      have hy := hh.2.2 y.val y.property.1 y.property.2
      cases i <;> simp [hubMap, completeBipartiteGraph_adj, hy]
  | inr x =>
    cases y with
    | inl j =>
      have hx := hh.2.2 x.val x.property.1 x.property.2
      cases j <;> simp [hubMap, completeBipartiteGraph_adj, hx.1.symm, hx.2.symm]
    | inr y =>
      have hx := hh.2.2 x.val x.property.1 x.property.2
      have hy := hh.2.2 y.val y.property.1 y.property.2
      have hn : ¬G.Adj x.val y.val := fun hadj => triangle_false htri hx.1 hy.1 hadj
      simp [hubMap, completeBipartiteGraph_adj, hn]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The explicit bipartite identification supplied by the two hubs. -/
def two_hubs_iso (htri : G.CliqueFree 3) {a b : V} (hh : TwoHubs G a b) :
    completeBipartiteGraph Bool {z : V // z ≠ a ∧ z ≠ b} ≃g G where
  toEquiv := Equiv.ofBijective (hubMap a b) (hubMap_bijective hh.1)
  map_rel_iff' := hubMap_adj htri hh _ _

/-- Classification of finite connected triangle-free graphs with minimum
degree two and matching number at most two. -/
theorem classify (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hnu : matchingNumber G ≤ 2)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    Nonempty (SimpleGraph.cycleGraph 5 ≃g G) ∨
      ∃ a b, TwoHubs G a b ∧ Nontrivial {z : V // z ≠ a ∧ z ≠ b} := by
  rcases exists_four_or_five_cycle hconn htri hnu hdeg with hf | hf
  · obtain ⟨f⟩ := hf
    exact Or.inr (four_cycle_two_hubs htri hnu f hdeg)
  · obtain ⟨f⟩ := hf
    exact Or.inl ⟨five_cycle_iso htri hnu f hdeg⟩

omit [Fintype V] in
/-- Appendix D.4, on the actual induced vertex set of an irreducible block. -/
theorem irreducible_classify (S : Finset V) (hS : Irreducible G S)
    (hc : 3 ≤ S.card) (htri : (G.induce (S : Set V)).CliqueFree 3)
    (hnu : matchingNumber (G.induce (S : Set V)) ≤ 2) :
    Nonempty (SimpleGraph.cycleGraph 5 ≃g G.induce (S : Set V)) ∨
      ∃ a b : {z // z ∈ (S : Set V)}, TwoHubs (G.induce (S : Set V)) a b ∧
        Nontrivial {z : {z // z ∈ (S : Set V)} // z ≠ a ∧ z ≠ b} := by
  apply classify (hS.connected (Finset.card_pos.mp (by omega))) htri hnu
  exact irreducible_two_neighbors S hS hc

theorem kappa_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (iso : G ≃g H) (r : ℝ) :
    kappa G r = kappa H r :=
  le_antisymm (GraphEmbeddingRetention.kappa_antitone iso.symm.toEmbedding r)
    (GraphEmbeddingRetention.kappa_antitone iso.toEmbedding r)

theorem kappa_of_two_hubs (htri : G.CliqueFree 3) {a b : V} (hh : TwoHubs G a b)
    [Nontrivial {z : V // z ≠ a ∧ z ≠ b}] (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = kappa (SimpleGraph.cycleGraph 4) r := by
  rw [← kappa_of_iso (two_hubs_iso htri hh)]
  simpa only [GraphC4.square_eq_cycleGraph] using
    GraphK2m.kappa_eq_square {z : V // z ≠ a ∧ z ≠ b} r hr

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Having an actual finite complete bipartite model with two hubs and at
least two leaves. -/
def HasWidthTwoModel (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (completeBipartiteGraph (Fin 2) (Fin m) ≃g G)

omit [DecidableRel G.Adj] in
theorem widthTwoModel_of_hubs (htri : G.CliqueFree 3) {a b : V} (hh : TwoHubs G a b)
    [Nontrivial {z : V // z ≠ a ∧ z ≠ b}] : HasWidthTwoModel G := by
  let L := {z : V // z ≠ a ∧ z ≠ b}
  refine ⟨Fintype.card L, ?_, ?_⟩
  · have h : 1 < Fintype.card L := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  · let iso := SimpleGraph.completeBipartiteGraphCongr finTwoEquiv (Fintype.equivFin L).symm
    exact ⟨iso.trans (two_hubs_iso htri hh)⟩

theorem kappa_of_widthTwoModel (h : HasWidthTwoModel G) (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = kappa (SimpleGraph.cycleGraph 4) r := by
  obtain ⟨m, hm, ⟨iso⟩⟩ := h
  let : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [← kappa_of_iso iso]
  exact GraphK2m.kappa_completeBipartite_fin_two (Fin m) r hr

omit [Fintype V] in
/-- The classification in the usual named finite graph models. -/
theorem irreducible_classify_models (S : Finset V) (hS : Irreducible G S)
    (hc : 3 ≤ S.card) (htri : (G.induce (S : Set V)).CliqueFree 3)
    (hnu : matchingNumber (G.induce (S : Set V)) ≤ 2) :
    Nonempty (SimpleGraph.cycleGraph 5 ≃g G.induce (S : Set V)) ∨
      HasWidthTwoModel (G.induce (S : Set V)) := by
  rcases irreducible_classify S hS hc htri hnu with hp | ⟨a, b, hh, hn⟩
  · exact Or.inl hp
  · let := hn
    exact Or.inr (widthTwoModel_of_hubs htri hh)

end

end UnifiedPSD.RankTwoGraphStructure
