import RankTwoCycleClassification

/-! # A four-cycle forces the complete bipartite block -/

namespace UnifiedPSD.RankTwoGraphStructure

open GraphPairCapacity

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem four_cycle_induced (htri : G.CliqueFree 3)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G) (i j : Fin 4) :
    G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    have hne : i ≠ j := fun he => hij.ne (congrArg f he)
    have hc : ∀ i j : Fin 4, i ≠ j → ¬(SimpleGraph.cycleGraph 4).Adj i j →
        ∃ k, (SimpleGraph.cycleGraph 4).Adj i k ∧ (SimpleGraph.cycleGraph 4).Adj j k := by
      decide
    obtain ⟨k, hik, hjk⟩ := hc i j hne hn
    exact triangle_false htri hij (f.toHom.map_adj hik) (f.toHom.map_adj hjk)
  · exact f.toHom.map_adj

theorem outside_neighbors_inside (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G)
    {z u : V} (hz : z ∉ Set.range f) (hzu : G.Adj z u) : u ∈ Set.range f := by
  by_contra hu
  exact outside_edge_impossible hnu f f.injective
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)) hz hu hzu

/-- Each outside vertex uses one opposite pair of the four-cycle. -/
theorem outside_pair (htri : G.CliqueFree 3) (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b)
    {z : V} (hz : z ∉ Set.range f) :
    (G.Adj z (f 0) ∧ G.Adj z (f 2)) ∨ (G.Adj z (f 1) ∧ G.Adj z (f 3)) := by
  obtain ⟨a, b, hab, hza, hzb⟩ := hdeg z
  obtain ⟨i, rfl⟩ := outside_neighbors_inside hnu f hz hza
  obtain ⟨j, rfl⟩ := outside_neighbors_inside hnu f hz hzb
  have hij : i ≠ j := fun he => hab (congrArg f he)
  have hn : ¬(SimpleGraph.cycleGraph 4).Adj i j :=
    fun hc => triangle_false htri hza hzb (f.toHom.map_adj hc)
  have hop : ∀ i j : Fin 4, i ≠ j → ¬(SimpleGraph.cycleGraph 4).Adj i j →
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
    decide
  rcases hop i j hij hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hza, hzb⟩
  · exact Or.inl ⟨hzb, hza⟩
  · exact Or.inr ⟨hza, hzb⟩
  · exact Or.inr ⟨hzb, hza⟩

/-- The two possible opposite pairs cannot both occur outside the cycle. -/
theorem opposite_outsiders_impossible (htri : G.CliqueFree 3)
    (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G)
    {x y : V} (hx : x ∉ Set.range f) (hy : y ∉ Set.range f)
    (hx0 : G.Adj x (f 0)) (hy1 : G.Adj y (f 1)) : False := by
  have hxy : x ≠ y := by
    intro he
    subst y
    exact triangle_false htri hx0 hy1
      (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1))
  let base : Fin 6 → V := Fin.cons x (Fin.cons y f)
  have hbase : Function.Injective base := by
    apply Fin.cons_injective_of_injective
    · simp only [Fin.range_cons, Set.mem_insert_iff, not_or]
      exact ⟨hxy, hx⟩
    · exact Fin.cons_injective_of_injective hy f.injective
  let v : Fin 6 → V := base ∘ Equiv.swap 1 2
  have hinj : Function.Injective v := hbase.comp (Equiv.swap 1 2).injective
  apply three_edges_impossible hnu v hinj
  · change G.Adj x (f 0)
    exact hx0
  · change G.Adj y (f 1)
    exact hy1
  · change G.Adj (f 2) (f 3)
    exact f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
def TwoHubs (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ ∀ z, z ≠ a → z ≠ b → G.Adj a z ∧ G.Adj b z

/-- A genuine four-cycle supplies the two hubs, and at least two leaves. -/
theorem four_cycle_two_hubs (htri : G.CliqueFree 3) (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ a b, TwoHubs G a b ∧ Nontrivial {z : V // z ≠ a ∧ z ≠ b} := by
  have hinj : Function.Injective (f : Fin 4 → V) := f.injective
  have h02 : f 0 ≠ f 2 := fun he => (by decide : (0 : Fin 4) ≠ 2) (f.injective he)
  have h13 : f 1 ≠ f 3 := fun he => (by decide : (1 : Fin 4) ≠ 3) (f.injective he)
  have hcycle : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
    fun _ _ => f.toHom.map_adj
  by_cases hex : ∃ x, x ∉ Set.range f ∧ G.Adj x (f 0)
  · obtain ⟨x, hx, hx0⟩ := hex
    refine ⟨f 0, f 2, ⟨h02, ?_, ?_⟩, ?_⟩
    · simpa only [four_cycle_induced htri f] using (by decide : ¬(SimpleGraph.cycleGraph 4).Adj 0 2)
    · intro z hz0 hz2
      by_cases hz : z ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hz
        fin_cases i
        · exact False.elim (hz0 rfl)
        · exact ⟨hcycle 0 1 (by decide), hcycle 2 1 (by decide)⟩
        · exact False.elim (hz2 rfl)
        · exact ⟨hcycle 0 3 (by decide), hcycle 2 3 (by decide)⟩
      · rcases outside_pair htri hnu f hdeg hz with hp | hp
        · exact ⟨hp.1.symm, hp.2.symm⟩
        · exact False.elim (opposite_outsiders_impossible htri hnu f hx hz hx0 hp.1)
    · refine ⟨⟨⟨f 1, ?_, ?_⟩, ⟨f 3, ?_, ?_⟩, ?_⟩⟩
      all_goals simp [hinj.eq_iff]
  · refine ⟨f 1, f 3, ⟨h13, ?_, ?_⟩, ?_⟩
    · simpa only [four_cycle_induced htri f] using (by decide : ¬(SimpleGraph.cycleGraph 4).Adj 1 3)
    · intro z hz1 hz3
      by_cases hz : z ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hz
        fin_cases i
        · exact ⟨hcycle 1 0 (by decide), hcycle 3 0 (by decide)⟩
        · exact False.elim (hz1 rfl)
        · exact ⟨hcycle 1 2 (by decide), hcycle 3 2 (by decide)⟩
        · exact False.elim (hz3 rfl)
      · rcases outside_pair htri hnu f hdeg hz with hp | hp
        · exact False.elim (hex ⟨z, hz, hp.1⟩)
        · exact ⟨hp.1.symm, hp.2.symm⟩
    · refine ⟨⟨⟨f 0, ?_, ?_⟩, ⟨f 2, ?_, ?_⟩, ?_⟩⟩
      all_goals simp [hinj.eq_iff]

end

end UnifiedPSD.RankTwoGraphStructure
