import RankTwoGraphStructure

/-! # The five-cycle case of the small-matching block classification -/

namespace UnifiedPSD.RankTwoGraphStructure

open GraphPairCapacity

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem outside_edge_impossible (hnu : matchingNumber G ≤ 2)
    (f : Fin 4 → V) (hf : Function.Injective f)
    (h01 : G.Adj (f 0) (f 1)) (h23 : G.Adj (f 2) (f 3))
    {z u : V} (hz : z ∉ Set.range f) (hu : u ∉ Set.range f)
    (hzu : G.Adj z u) : False := by
  let v : Fin 6 → V := Fin.cons z (Fin.cons u f)
  have hinj : Function.Injective v := by
    apply Fin.cons_injective_of_injective
    · simp only [Fin.range_cons, Set.mem_insert_iff, not_or]
      exact ⟨hzu.ne, hz⟩
    · exact Fin.cons_injective_of_injective hu hf
  exact three_edges_impossible hnu v hinj hzu h01 h23

theorem five_cycle_surjective (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 5) G)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    Function.Surjective f := by
  intro z
  by_contra hz
  have hzr : z ∉ Set.range f := hz
  obtain ⟨u, _, _, hzu, _⟩ := hdeg z
  by_cases hu : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu
    let rot : Fin 5 → V := fun j => f (i + j)
    have hrot : Function.Injective rot := by
      intro j k he
      exact add_left_cancel (f.injective he)
    have hzrot : z ∉ Set.range rot := by
      rintro ⟨j, hj⟩
      exact hzr ⟨i + j, hj⟩
    let v : Fin 6 → V := Fin.cons z rot
    have hinj : Function.Injective v := Fin.cons_injective_of_injective hzrot hrot
    apply three_edges_impossible hnu v hinj
    · simpa [v, rot] using hzu
    · apply f.toHom.map_adj
      change (SimpleGraph.cycleGraph 5).Adj (i + 1) (i + 2)
      fin_cases i <;> decide
    · apply f.toHom.map_adj
      change (SimpleGraph.cycleGraph 5).Adj (i + 3) (i + 4)
      fin_cases i <;> decide
  · let f4 : Fin 4 → V := fun i => f (Fin.castLE (by decide) i)
    have h4 : Function.Injective f4 := f.injective.comp (Fin.castLE_injective (by decide))
    have hz4 : z ∉ Set.range f4 := by
      rintro ⟨i, hi⟩
      exact hzr ⟨Fin.castLE (by decide) i, hi⟩
    have hu4 : u ∉ Set.range f4 := by
      rintro ⟨i, hi⟩
      exact hu ⟨Fin.castLE (by decide) i, hi⟩
    exact outside_edge_impossible hnu f4 h4
      (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1))
      (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 5).Adj 2 3)) hz4 hu4 hzu

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem five_cycle_induced (htri : G.CliqueFree 3)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 5) G) (i j : Fin 5) :
    G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    have hne : i ≠ j := fun he => hij.ne (congrArg f he)
    have hc : ∀ i j : Fin 5, i ≠ j → ¬(SimpleGraph.cycleGraph 5).Adj i j →
        ∃ k, (SimpleGraph.cycleGraph 5).Adj i k ∧ (SimpleGraph.cycleGraph 5).Adj j k := by
      decide
    obtain ⟨k, hik, hjk⟩ := hc i j hne hn
    exact triangle_false htri hij (f.toHom.map_adj hik) (f.toHom.map_adj hjk)
  · exact f.toHom.map_adj

/-- A five-cycle in a finite triangle-free graph with minimum degree two
and matching number at most two exhausts the graph and has no chords. -/
def five_cycle_iso (htri : G.CliqueFree 3) (hnu : matchingNumber G ≤ 2)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph 5) G)
    (hdeg : ∀ v : V, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    SimpleGraph.cycleGraph 5 ≃g G where
  toEquiv := Equiv.ofBijective f ⟨f.injective, five_cycle_surjective hnu f hdeg⟩
  map_rel_iff' := five_cycle_induced htri f _ _

end

end UnifiedPSD.RankTwoGraphStructure
