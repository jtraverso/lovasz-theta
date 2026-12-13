import GraphClassThresholds
import LocalMinimumRetention
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! The proved interval for the two unknown quadratic infima in Section 7.2.
Finite vertex labels range over every n, and no value for either unknown
infimum is assumed or determined. -/

namespace UnifiedPSD.GraphQuadraticInfima

open GraphPoweredRetention
open scoped Classical
noncomputable section

def triangleFreeValues : Set ℝ :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ x = kappa G 2}

def bipartiteValues : Set ℝ :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite ∧ x = kappa G 2}

def triangleFreeInfimum : ℝ := sInf triangleFreeValues
def bipartiteInfimum : ℝ := sInf bipartiteValues

/-- Using Fin n loses no finite triangle-free graph, regardless of its
original vertex labels. -/
theorem triangleFree_value_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    kappa G 2 ∈ triangleFreeValues := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  let iso : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hH : H.CliqueFree 3 := by
    intro T hT
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := H.is3Clique_iff.mp hT
    exact RankTwoGraphStructure.triangle_false hG
      (iso.map_rel_iff.mpr hab) (iso.map_rel_iff.mpr hac) (iso.map_rel_iff.mpr hbc)
  exact ⟨Fintype.card V, H, hH, (RankTwoGraphStructure.kappa_of_iso iso 2).symm⟩

/-- The same label invariance for the bipartite infimum. -/
theorem bipartite_value_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    kappa G 2 ∈ bipartiteValues := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  let iso : H ≃g G := SimpleGraph.Iso.comap e.symm G
  exact ⟨Fintype.card V, H, SimpleGraph.Colorable.of_hom iso.toHom hG,
    (RankTwoGraphStructure.kappa_of_iso iso 2).symm⟩

theorem bipartiteValues_subset : bipartiteValues ⊆ triangleFreeValues := by
  rintro x ⟨n, G, hG, rfl⟩
  exact ⟨n, G, hG.cliqueFree (by decide : 2 < 3), rfl⟩

theorem square_bipartite : GraphC4.square.IsBipartite := by
  rw [GraphC4.square_eq_cycleGraph]
  exact SimpleGraph.IsBipartite.cycleGraph_of_even (by decide : Even 4)

theorem seven_eighths_mem_bipartiteValues : (7 / 8 : ℝ) ∈ bipartiteValues := by
  refine ⟨4, GraphC4.square, square_bipartite, ?_⟩
  convert GraphC4.kappa_square_two.symm using 1
  congr 1

theorem triangleFreeValues_bddBelow : BddBelow triangleFreeValues := by
  refine ⟨0, ?_⟩
  rintro x ⟨n, G, _, rfl⟩
  exact kappa_nonneg G 2

theorem bipartiteValues_bddBelow : BddBelow bipartiteValues :=
  triangleFreeValues_bddBelow.mono bipartiteValues_subset

theorem infima_bounds :
    (1 / 2 : ℝ) ≤ triangleFreeInfimum ∧
    triangleFreeInfimum ≤ bipartiteInfimum ∧ bipartiteInfimum ≤ 7 / 8 := by
  have hneB : bipartiteValues.Nonempty := ⟨_, seven_eighths_mem_bipartiteValues⟩
  have hneT : triangleFreeValues.Nonempty := hneB.mono bipartiteValues_subset
  refine ⟨le_csInf hneT ?_, le_csInf hneB ?_, ?_⟩
  · rintro x ⟨n, G, hG, rfl⟩
    exact LocalMinimumRetention.half_le_kappa_triangleFree G hG 2 le_rfl
  · intro x hx
    exact csInf_le triangleFreeValues_bddBelow (bipartiteValues_subset hx)
  · exact csInf_le bipartiteValues_bddBelow seven_eighths_mem_bipartiteValues

end
end UnifiedPSD.GraphQuadraticInfima
