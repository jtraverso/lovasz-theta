import RationalComputedPairLaws
import RationalNormalization
import GraphPoissonAllocation
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Prod.Lex

/-! # Executable pair-law tables on actual graph edges

Unordered edges are ordered and evaluated through their canonical sorted
endpoints. The numerical program does not use the noncomputable `out`
representative used by the existing mathematical graph interface.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalGraphPairProgram

open GraphPairCapacity GraphPoissonAllocation GeneralPairCapacity PoissonRankTwo
  RationalNormalization

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

@[instance_reducible] def edgeOrder : LinearOrder G.edgeSet :=
  LinearOrder.lift' (fun e : G.edgeSet => toLex (Sym2.sortEquiv e.val).val) (by
    intro a b hab
    exact Subtype.ext (Sym2.sortEquiv.injective (Subtype.ext (congrArg ofLex hab))))

local instance : LinearOrder G.edgeSet := edgeOrder G

def compatible (e f : G.edgeSet) : Prop := Disjoint e.val.toFinset f.val.toFinset

instance : DecidableRel (compatible G) := fun _ _ => inferInstanceAs (Decidable (Disjoint _ _))

def weight (z : G.edgeSet → ℚ) : Option (G.edgeSet ⊕ (G.edgeSet × G.edgeSet)) → ℚ :=
  RationalComputedPairLaws.weight (compatible G) z

theorem weight_realizes (hnu : matchingNumber G ≤ 2)
    (z : G.edgeSet → ℚ) (hz : ∀ e, 0 ≤ z e)
    (hadm : PoissonAdmissible G (fun e => (z e : ℝ))) :
    ∃ law : FinitePoissonLaw (pairState (EdgeCompatible G)) (fun e => (z e : ℝ)),
      ∀ s, law.weight s = (weight G z s : ℝ) := by
  have hzR : ∀ e, (0 : ℝ) ≤ (z e : ℝ) := fun e => by exact_mod_cast hz e
  have hm := (graph_poisson_iff_pair_capacities G hnu (fun e => (z e : ℝ)) hzR).mp hadm
  have hd : (fun a b => @LinearOrder.toDecidableEq _ (edgeOrder G) a b) =
      (inferInstance : DecidableEq G.edgeSet) := Subsingleton.elim _ _
  have h := RationalComputedPairLaws.computed_pair_law (compatible G)
    (fun _ _ h => h.symm) (no_compatible_triangle G hnu) z hz hm
  rw [hd] at h
  exact h

def squaredEdge (Q : Matrix V V ℚ) (e : G.edgeSet) : ℚ :=
  normalizedSquares Q e.val.inf e.val.sup

omit [Fintype V] in
theorem normalizedSquares_symmetric (Q : Matrix V V ℚ)
    (hsym : ∀ u v, Q u v = Q v u) (u v : V) :
    normalizedSquares Q u v = normalizedSquares Q v u := by
  by_cases huv : u = v
  · subst v
    rfl
  · simp only [normalizedSquares, ite_eq_right huv, ite_eq_right (Ne.symm huv),
      hsym u v, mul_comm]

omit [Fintype V] [DecidableRel G.Adj] in
theorem squaredEdge_eq (Q : Matrix V V ℚ) (hsym : ∀ u v, Q u v = Q v u)
    (e : G.edgeSet) :
    squaredEdge G Q e = normalizedSquares Q (edgeLeft G e) (edgeRight G e) := by
  have he : s(e.val.inf, e.val.sup) = s(edgeLeft G e, edgeRight G e) :=
    (Sym2.sortEquiv.left_inv e.val).trans (edge_rep G e).symm
  rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp only [squaredEdge, hu, hv]
  · simp only [squaredEdge, hu, hv]
    exact normalizedSquares_symmetric Q hsym _ _

def marginals (ρ : ℚ) (Q : Matrix V V ℚ) : G.edgeSet → ℚ :=
  fun e => ρ * squaredEdge G Q e

def matrixWeight (ρ : ℚ) (Q : Matrix V V ℚ) :
    Option (G.edgeSet ⊕ (G.edgeSet × G.edgeSet)) → ℚ :=
  weight G (marginals G ρ Q)

end UnifiedPSD.RationalGraphPairProgram
