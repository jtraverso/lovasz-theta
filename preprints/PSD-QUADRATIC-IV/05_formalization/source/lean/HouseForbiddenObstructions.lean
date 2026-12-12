import GraphHouse
import GraphChordalRationality

/-! The house refutes the forbidden-induced-K4/gem characterization on
general graphs. The two forbidden-subgraph exclusions are checked on the
same graph as the exact irrational optimum. -/

namespace UnifiedPSD.HouseForbiddenObstructions
open GraphHouse ChordalForbidden GraphRationality GraphChordalRationality

theorem house_no_four_clique : ∀ a b c d : Fin 5,
    house.Adj a b → house.Adj a c → house.Adj a d →
    house.Adj b c → house.Adj b d → house.Adj c d → False := by
  decide

theorem house_noK4 : NoK4 house := by
  rintro ⟨f⟩
  exact house_no_four_clique (f 0) (f 1) (f 2) (f 3)
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))
    (f.toHom.map_adj (by simp [GraphK4Rationality.complete]))

theorem house_has_non_neighbor (v : Fin 5) :
    ∃ w : Fin 5, w ≠ v ∧ ¬ house.Adj v w := by
  fin_cases v
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

theorem house_noGem : NoGem house := by
  rintro ⟨f⟩
  have hf : Function.Surjective f := Finite.surjective_of_injective f.injective
  obtain ⟨w, hne, hnon⟩ := house_has_non_neighbor (f 0)
  obtain ⟨i, hi⟩ := hf w
  have hi0 : i ≠ 0 := by
    intro h
    subst i
    exact hne hi.symm
  have hadj : GraphGemRationality.gem.Adj 0 i := by
    exact ⟨Ne.symm hi0, Or.inl rfl⟩
  apply hnon
  rw [← hi]
  exact f.toHom.map_adj hadj

theorem house_not_chordal : ¬ house.IsChordal := by
  intro hch
  exact not_universallyRational
    ((universallyRational_iff_forbidden hch).mpr ⟨house_noK4, house_noGem⟩)

open scoped Classical

/-- Strictness of the inclusion into graphs excluding induced K4 and gems. -/
theorem forbidden_exclusions_do_not_imply_rationality :
    ∃ G : SimpleGraph (Fin 5), NoK4 G ∧ NoGem G ∧ ¬ UniversallyRational G := by
  refine ⟨house, house_noK4, house_noGem, ?_⟩
  have hdec : (fun a b => Classical.propDecidable (house.Adj a b)) =
      GraphHouse.instDecidableRelFinOfNatNatAdjHouse := Subsingleton.elim _ _
  exact (congrArg (fun d : DecidableRel house.Adj =>
    ¬ @UniversallyRational (Fin 5) (Fin.fintype 5) house d) hdec).mpr
    not_universallyRational

end UnifiedPSD.HouseForbiddenObstructions
