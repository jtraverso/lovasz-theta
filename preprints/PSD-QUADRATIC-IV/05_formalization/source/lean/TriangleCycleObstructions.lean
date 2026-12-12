import TriangleCycleProperBlocks
import GraphHouse
import GraphRationalityEmbedding
import Mathlib.Logic.Equiv.Fin.Basic

/-! The precise conditional assertion of Section 7.1.

Conjecture 7.1 is an explicit hypothesis in the obstruction results.
The house case is separately identified with the already verified actual
five-vertex house, and its irrationality is unconditional.
-/

namespace UnifiedPSD.TriangleCycleFamily

open FiniteBlockDecomposition ChordalBookStructure GraphBlockGraphs
open GraphRationality GraphBookTriangleDP

def houseIso : graph 4 ≃g GraphHouse.house where
  toEquiv := finSuccEquivLast.symm
  map_rel_iff' := by decide

theorem houseIso_apex : houseIso none = (4 : Fin 5) := rfl
theorem houseIso_cycle (i : Fin 4) : houseIso (some i) = i.castSucc := by
  exact finSuccEquivLast_symm_some i

theorem four_not_universallyRational : ¬ UniversallyRational (graph 4) := by
  intro h
  exact GraphHouse.not_universallyRational
    (GraphRationalityEmbedding.universallyRational_iso houseIso.symm h)

theorem not_positive_class {k : ℕ} (hk : 4 ≤ k) : ¬ BookOrTriangleFreeBlocks (graph k) := by
  intro h
  have hb : Finset.univ ∈ blocks (graph k) Finset.univ := by rw [one_block hk]; simp
  rcases h Finset.univ hb with hbook | htri
  · exact not_book hk hbook
  · apply htri {none,some (zero hk),some (one hk)}
    apply (blockGraph (graph k) Finset.univ).is3Clique_triple_iff.mpr
    have ht := has_triangle hk
    exact ⟨⟨ht.1,Finset.mem_univ _,Finset.mem_univ _⟩,
      ⟨ht.2.1,Finset.mem_univ _,Finset.mem_univ _⟩,
      ⟨ht.2.2,Finset.mem_univ _,Finset.mem_univ _⟩⟩

/-- The necessary direction of the open Conjecture 7.1, stated as a
proposition rather than introduced as an axiom. Its positive direction
is already a theorem of the formal development. -/
def RationalityNecessity : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    UniversallyRational G → BookOrTriangleFreeBlocks G

theorem conditional_not_universallyRational (hNec : RationalityNecessity)
    {k : ℕ} (hk : 4 ≤ k) : ¬ UniversallyRational (graph k) := by
  intro h
  exact not_positive_class hk (hNec (Option (Fin k)) (graph k) h)

def MinimalInducedObstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ UniversallyRational G ∧
    ∀ S : Finset V, S ≠ Finset.univ → UniversallyRational (G.induce (S : Set V))

theorem conditional_minimal_obstruction (hNec : RationalityNecessity)
    {k : ℕ} (hk : 4 ≤ k) : MinimalInducedObstruction (graph k) :=
  ⟨conditional_not_universallyRational hNec hk,proper_induced_universallyRational hk⟩

theorem house_minimal_obstruction : MinimalInducedObstruction (graph 4) :=
  ⟨four_not_universallyRational,proper_induced_universallyRational (by decide)⟩

theorem pairwise_nonisomorphic (i j : ℕ) (hij : i ≠ j) :
    ¬ Nonempty (graph (i+4) ≃g graph (j+4)) := by
  rintro ⟨e⟩
  have he := iso_order e
  omega

theorem infinitely_many_orders :
    (Set.range (fun i : ℕ => Fintype.card (Option (Fin (i+4))))).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j hij
  simp only [order] at hij
  omega

/-- An infinite sequence of pairwise nonisomorphic minimal induced
obstructions, conditional precisely on the necessary direction of 7.1. -/
theorem infinite_conditional_obstructions (hNec : RationalityNecessity) :
    (∀ i : ℕ, MinimalInducedObstruction (graph (i+4))) ∧
    (∀ i j : ℕ, i ≠ j → ¬ Nonempty (graph (i+4) ≃g graph (j+4))) := by
  exact ⟨fun i => conditional_minimal_obstruction hNec (by omega),pairwise_nonisomorphic⟩

end UnifiedPSD.TriangleCycleFamily
