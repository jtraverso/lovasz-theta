import HouseForbiddenObstructions
import FiniteBlockConnectivity
import GraphC4

/-! The structural facts about the five-vertex wheel printed in Section 7.1.
No assertion about its universal rationality is made here. -/

namespace UnifiedPSD.WheelStructuralFacts

open FiniteBlockDecomposition ChordalBookStructure ChordalForbidden

def wheel : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.val + j.val) % 2 = 1)
  symm := ⟨by intro i j h; exact ⟨h.1.symm, by simpa [Nat.add_comm, or_comm, or_left_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

instance : DecidableRel wheel.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.val + j.val) % 2 = 1)))

/-- The rim is the induced four-cycle and vertex zero is universal. -/
theorem wheel_description :
    (∀ i : Fin 4, wheel.Adj 0 i.succ) ∧
    (∀ i j : Fin 4, wheel.Adj i.succ j.succ ↔ GraphC4.square.Adj i j) := by
  constructor
  · decide
  · decide

private theorem path_of_length_two (u v : Fin 5) :
    u = v ∨ wheel.Adj u v ∨ ∃ t, wheel.Adj u t ∧ wheel.Adj t v := by
  revert u v
  decide

private theorem deleted_path_of_length_two (c u v : Fin 5)
    (hu : u ≠ c) (hv : v ≠ c) :
    u = v ∨ wheel.Adj u v ∨ ∃ t, t ≠ c ∧ wheel.Adj u t ∧ wheel.Adj t v := by
  revert c u v
  decide

theorem wheel_irreducible : Irreducible wheel Finset.univ := by
  apply irreducible_of_preconnected_erase
  · intro u v
    rcases path_of_length_two u.val v.val with h | h | ⟨t, hut, htv⟩
    · have huv : u = v := Subtype.ext h
      subst v
      exact SimpleGraph.Reachable.refl u
    · exact (show (wheel.induce (↑(Finset.univ : Finset (Fin 5)))).Adj u v from h).reachable
    · let t' : (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨t, Finset.mem_univ _⟩
      exact (show (wheel.induce (↑(Finset.univ : Finset (Fin 5)))).Adj u t' from hut).reachable.trans
        (show (wheel.induce (↑(Finset.univ : Finset (Fin 5)))).Adj t' v from htv).reachable
  · intro c _ u v
    have hu : u.val ≠ c := (Finset.mem_erase.mp u.property).1
    have hv : v.val ≠ c := (Finset.mem_erase.mp v.property).1
    rcases deleted_path_of_length_two c u.val v.val hu hv with h | h | ⟨t, htc, hut, htv⟩
    · have huv : u = v := Subtype.ext h
      subst v
      exact SimpleGraph.Reachable.refl u
    · exact (show (wheel.induce (↑((Finset.univ : Finset (Fin 5)).erase c))).Adj u v from h).reachable
    · let t' : (↑((Finset.univ : Finset (Fin 5)).erase c) : Set (Fin 5)) :=
        ⟨t, Finset.mem_erase.mpr ⟨htc, Finset.mem_univ _⟩⟩
      exact (show (wheel.induce (↑((Finset.univ : Finset (Fin 5)).erase c))).Adj u t' from hut).reachable.trans
        (show (wheel.induce (↑((Finset.univ : Finset (Fin 5)).erase c))).Adj t' v from htv).reachable

theorem wheel_one_block : blocks wheel Finset.univ = {Finset.univ} := by
  ext B
  rw [mem_blocks_iff, Finset.mem_singleton]
  constructor
  · intro hB
    exact (hB.2.2.2 Finset.univ hB.1 (Finset.Subset.refl _) wheel_irreducible).symm
  · rintro rfl
    refine ⟨Finset.Subset.refl _, by decide, wheel_irreducible, ?_⟩
    intro T hBT hTS _
    exact Finset.Subset.antisymm hTS hBT

theorem wheel_has_triangle : wheel.Adj 0 1 ∧ wheel.Adj 0 2 ∧ wheel.Adj 1 2 := by
  decide

private theorem nonsimplicial_witness (v : Fin 5) :
    ∃ a b : Fin 5, wheel.Adj v a ∧ wheel.Adj v b ∧ a ≠ b ∧ ¬ wheel.Adj a b := by
  revert v
  decide

theorem wheel_not_chordal : ¬ wheel.IsChordal := by
  intro hch
  obtain ⟨v, hv⟩ := hch.exists_isSimplicial
  obtain ⟨a, b, hva, hvb, hab, hnon⟩ := nonsimplicial_witness v
  exact hnon (hv hva hvb hab)

private theorem nonbook_witness (a b : Fin 5) (hab : a ≠ b) :
    ∃ u v : Fin 5,
      ¬ (wheel.Adj u v ↔ u ≠ v ∧ (u = a ∨ u = b ∨ v = a ∨ v = b)) := by
  revert a b
  decide

theorem wheel_not_book : ¬ ∃ a b, BookOn wheel Finset.univ a b := by
  rintro ⟨a, b, h⟩
  obtain ⟨u, v, hbad⟩ := nonbook_witness a b h.hubs_ne
  exact hbad (h.adj_iff u (Finset.mem_univ _) v (Finset.mem_univ _))

private theorem no_four_clique : ∀ a b c d : Fin 5,
    wheel.Adj a b → wheel.Adj a c → wheel.Adj a d →
    wheel.Adj b c → wheel.Adj b d → wheel.Adj c d → False := by
  decide

theorem wheel_noK4 : NoK4 wheel := by
  rintro ⟨f⟩
  exact no_four_clique (f 0) (f 1) (f 2) (f 3)
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))

theorem wheel_degree_lower (v : Fin 5) : 3 ≤ wheel.degree v := by
  revert v
  decide

theorem wheel_noGem : NoGem wheel := by
  rintro ⟨f⟩
  have hf : Function.Surjective f := Finite.surjective_of_injective f.injective
  have hd := SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range
    (f := f) (v := 1) (by intro w _; exact hf w)
  have hg : GraphGemRationality.gem.degree 1 = 2 := by decide
  have hl := wheel_degree_lower (f 1)
  omega

theorem wheel_noHouse : ¬ Nonempty (GraphHouse.house ↪g wheel) := by
  rintro ⟨f⟩
  have hf : Function.Surjective f := Finite.surjective_of_injective f.injective
  have hd := SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range
    (f := f) (v := 4) (by intro w _; exact hf w)
  have hh : GraphHouse.house.degree 4 = 2 := by decide
  have hl := wheel_degree_lower (f 4)
  omega

end UnifiedPSD.WheelStructuralFacts
