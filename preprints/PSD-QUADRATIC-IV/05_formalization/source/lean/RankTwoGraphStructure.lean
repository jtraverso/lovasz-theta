import FiniteBlockConnectivity
import GraphPairCapacity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Small-matching triangle-free blocks: the cycle reduction

The graph hypotheses below concern the actual finite graph.  The first
lemma extracts minimum degree two from the absence of a separator of order
at most one.  A genuine cycle then has length four or five: three disjoint
edges rule out longer cycles and triangle-freeness rules out length three.
-/

namespace UnifiedPSD.RankTwoGraphStructure

open FiniteBlockDecomposition GraphPairCapacity

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem triangle_false (htri : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  G.isIndepSet_neighborSet_of_triangleFree htri a hab hac hbc.ne hbc

/-- Three explicitly disjoint graph edges contradict the matching bound. -/
theorem three_edges_impossible (hnu : matchingNumber G ≤ 2)
    (v : Fin 6 → V) (hinj : Function.Injective v)
    (h01 : G.Adj (v 0) (v 1)) (h23 : G.Adj (v 2) (v 3))
    (h45 : G.Adj (v 4) (v 5)) : False := by
  let e : G.edgeSet := ⟨s(v 0, v 1), h01⟩
  let f : G.edgeSet := ⟨s(v 2, v 3), h23⟩
  let g : G.edgeSet := ⟨s(v 4, v 5), h45⟩
  apply no_compatible_triangle G hnu e f g
  all_goals
    simp [EdgeCompatible, e, f, g, Finset.disjoint_left, hinj.eq_iff]

omit [Fintype V] in
/-- Every vertex of a block with at least three vertices has two distinct
neighbors in that block. -/
theorem irreducible_two_neighbors (S : Finset V) (hS : Irreducible G S)
    (hc : 3 ≤ S.card) (v : {v // v ∈ (S : Set V)}) :
    ∃ a b : {v // v ∈ (S : Set V)}, a ≠ b ∧
      (G.induce (S : Set V)).Adj v a ∧ (G.induce (S : Set V)).Adj v b := by
  classical
  by_contra htwo
  have huniq : ∀ a b, a ∈ S → b ∈ S → G.Adj v.val a → G.Adj v.val b → a = b := by
    intro a b ha hb hva hvb
    by_contra hab
    exact htwo ⟨⟨a, ha⟩, ⟨b, hb⟩, by simpa using hab, hva, hvb⟩
  obtain ⟨c, hcS, hcv, hall⟩ : ∃ c ∈ S, c ≠ v.val ∧
      ∀ a ∈ S, G.Adj v.val a → a = c := by
    by_cases hn : ∃ c ∈ S, G.Adj v.val c
    · obtain ⟨c, hcS, hvc⟩ := hn
      exact ⟨c, hcS, hvc.ne.symm, fun a ha hva => huniq a c ha hcS hva hvc⟩
    · obtain ⟨c, hcS, hcv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v.val
      exact ⟨c, hcS, hcv, fun a ha hva => False.elim (hn ⟨a, ha, hva⟩)⟩
  let cut : Separation G S := {
    left := {v.val, c}
    right := S.erase v.val
    left_strict := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact v.property
        · exact Finset.mem_singleton.mp hx ▸ hcS
      intro he
      have hh : S.card = 2 := by rw [← he]; simp [hcv.symm]
      omega
    right_strict := Finset.erase_ssubset v.property
    union_eq := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨_, hx⟩)
        · exact v.property
        · exact hcS
        · exact hx
      · intro hx
        by_cases hv : x = v.val
        · exact Or.inl (Or.inl hv)
        · exact Or.inr ⟨hv, hx⟩
    inter_small := by
      apply le_trans (Finset.card_le_card (show {v.val, c} ∩ S.erase v.val ⊆ {c} from ?_))
        (by simp)
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hl, hr⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
      exact hl.resolve_left (Finset.mem_erase.mp hr).1
    no_cross := by
      intro x hx hxr y hy hyl hxy
      have hxS : x ∈ S := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact v.property
        · exact Finset.mem_singleton.mp hx ▸ hcS
      have hxv : x = v.val := by
        by_contra h
        exact hxr (Finset.mem_erase.mpr ⟨h, hxS⟩)
      subst x
      have hyc := hall y (Finset.mem_of_mem_erase hy) hxy
      exact hyl (by simp [hyc])
  }
  exact hS ⟨cut⟩

omit [DecidableEq V] in
/-- Minimum degree two in a nonempty finite connected graph supplies a cycle. -/
theorem exists_cycle_of_two_neighbors (hconn : G.Connected)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph n) G) := by
  classical
  have hn : Nontrivial V := by
    let v : V := Classical.choice hconn.nonempty
    obtain ⟨a, b, hab, _⟩ := hdeg v
    exact ⟨⟨a, b, hab⟩⟩
  let := hn
  have hacy : ¬ G.IsAcyclic := by
    intro hh
    have ht : G.IsTree := ⟨hconn, hh⟩
    obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    obtain ⟨a, b, hab, hva, hvb⟩ := hdeg v
    exact hab ((huniq a hva).trans (huniq b hvb).symm)
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at hacy
  push Not at hacy
  obtain ⟨n, hn, hcopy⟩ := hacy
  exact ⟨n, hn, hcopy⟩

private theorem cycle_consecutive {n : ℕ} (hn : 6 ≤ n) (i : Fin 3) :
    (SimpleGraph.cycleGraph n).Adj
      (Fin.castLE hn ⟨2 * i.val, by omega⟩)
      (Fin.castLE hn ⟨2 * i.val + 1, by omega⟩) := by
  apply SimpleGraph.cycleGraph_adj'.mpr
  right
  rw [Fin.sub_val_of_le]
  · simp
  · simp

/-- A cycle in a triangle-free graph with matching number at most two has
length four or five. -/
theorem cycle_length_four_or_five (htri : G.CliqueFree 3)
    (hnu : matchingNumber G ≤ 2) {n : ℕ} (hn : 3 ≤ n)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph n) G) : n = 4 ∨ n = 5 := by
  have hsmall : n < 6 := by
    by_contra h
    have h6 : 6 ≤ n := by omega
    let v : Fin 6 → V := fun i => f (Fin.castLE h6 i)
    apply three_edges_impossible hnu v (f.injective.comp (Fin.castLE_injective h6))
    · exact f.toHom.map_adj (cycle_consecutive h6 0)
    · exact f.toHom.map_adj (cycle_consecutive h6 1)
    · exact f.toHom.map_adj (cycle_consecutive h6 2)
  have hnot3 : n ≠ 3 := by
    intro he
    subst n
    exact triangle_false htri (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 0 1))
      (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 0 2))
      (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 3).Adj 1 2))
  omega

theorem exists_four_or_five_cycle (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hnu : matchingNumber G ≤ 2)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G) ∨
      Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph 5) G) := by
  obtain ⟨n, hn, ⟨f⟩⟩ := exists_cycle_of_two_neighbors hconn hdeg
  rcases cycle_length_four_or_five htri hnu hn f with rfl | rfl
  · exact Or.inl ⟨f⟩
  · exact Or.inr ⟨f⟩

end

end UnifiedPSD.RankTwoGraphStructure
