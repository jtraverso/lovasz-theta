import PentagonPSD
import PentagonLaw
import GraphPoweredRetention
import GraphTriangle
import EdgeLawTransport
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Full Poisson retention on the actual pentagon graph

This closes the graph-to-scalar-to-law chain: every supported PSD matrix is
sent to its squared edge vector, all path-minor constraints are proved, one
finite Poisson law is constructed, and its states are transported to the
actual graph. Independent thinning then proves κ_r(C₅)=1 for every r≥2.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphPentagon

open PentagonPSD PentagonScalar PentagonLaw GraphAllocation GraphPairCapacity
open GraphPoweredRetention GraphReciprocal GraphTriangle EdgeLawTransport GeneralPairCapacity

noncomputable section

theorem pentagon_eq_cycleGraph : pentagon = SimpleGraph.cycleGraph 5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def edgeLabel (i : Fin 5) : pentagon.edgeSet :=
  ⟨s(i, i + 1), by exact Or.inl rfl⟩

theorem edgeLabel_injective : Function.Injective edgeLabel := by
  intro i j h
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> norm_num [edgeLabel, Sym2.eq_iff] at *

theorem edgeLabel_surjective : Function.Surjective edgeLabel := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i i j
  have h := pentagon.mem_edgeSet.mp he
  fin_cases i <;> fin_cases j <;> simp [pentagon] at h
  all_goals solve
    | refine ⟨0, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨1, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨2, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨3, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨4, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide

def edgeEquiv : Fin 5 ≃ pentagon.edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

theorem edgeLabel_compatible (i j : Fin 5) :
    EdgeCompatible pentagon (edgeLabel i) (edgeLabel j) ↔ Compatible i j := by
  fin_cases i <;> fin_cases j <;> decide

def pairStateGraph (ω : Option (Fin 5 ⊕ (Fin 5 × Fin 5))) : MatchingState pentagon :=
  ⟨(pairState Compatible ω).map edgeEquiv.toEmbedding, by
    intro e he f hf hef
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
    exact (edgeLabel_compatible i j).mpr
      (pairState_pairwise Compatible compatible_symm ω hi hj
        (fun hij => hef (congrArg edgeLabel hij)))⟩

theorem poisson_of_pairLaw (z : Fin 5 → ℝ)
    (h : Nonempty (PoissonRankTwo.FinitePoissonLaw (pairState Compatible) z)) :
    PoissonAdmissible pentagon (fun e => z (edgeEquiv.symm e)) := by
  obtain ⟨law⟩ := h
  have hlaw := mapLaw edgeEquiv.toEmbedding (pairState Compatible) z law
  have hz : extendByZero edgeEquiv.toEmbedding z = fun e => z (edgeEquiv.symm e) := by
    funext e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    change extendByZero edgeEquiv.toEmbedding z (edgeEquiv.toEmbedding i) =
      z (edgeEquiv.symm (edgeEquiv i))
    rw [extendByZero_apply, Equiv.symm_apply_apply]
  rw [hz] at hlaw
  exact ⟨pushforwardLaw _ (fun s : MatchingState pentagon => s.val)
    pairStateGraph (fun _ => rfl) _ hlaw⟩

theorem edgeLabel_value (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation pentagon R) (i : Fin 5) :
    R (edgeLeft pentagon (edgeLabel i)) (edgeRight pentagon (edgeLabel i)) = R i (i + 1) := by
  exact edgeOfAdj_value pentagon R hR (Or.inl rfl)

/-- Complete quadratic retention from an arbitrary supported PSD matrix. -/
theorem full_retention_two (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation pentagon R) :
    PoissonAdmissible pentagon (poweredEdge pentagon R 2) := by
  have hlaw := poisson_of_pairLaw (squaredEdges R)
    (exists_poisson_law (squaredEdges R) (squaredEdges_constraints R hR))
  have heq : poweredEdge pentagon R 2 = fun e => squaredEdges R (edgeEquiv.symm e) := by
    funext e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    rw [Equiv.symm_apply_apply]
    change |R (edgeLeft pentagon (edgeLabel i)) (edgeRight pentagon (edgeLabel i))| ^ (2 : ℝ) = _
    rw [edgeLabel_value R hR, Real.rpow_two, sq_abs]
    rfl
  rw [heq]
  exact hlaw

/-- Proposition 4.8, pentagon part: full retention for all real exponents r≥2. -/
theorem kappa_pentagon (r : ℝ) (hr : 2 ≤ r) : kappa pentagon r = 1 := by
  have h2 : kappa pentagon 2 = 1 := (kappa_eq_one_iff pentagon 2).mpr full_retention_two
  have hm := kappa_mono pentagon (by norm_num : (0 : ℝ) ≤ 2) hr
  exact le_antisymm (kappa_le_one pentagon r) (by simpa only [h2] using hm)

/-- The same result on Mathlib's standard cycle graph definition. -/
theorem kappa_cycleGraph_five (r : ℝ) (hr : 2 ≤ r) :
    kappa (SimpleGraph.cycleGraph 5) r = 1 := by
  simpa only [pentagon_eq_cycleGraph] using kappa_pentagon r hr

end

end UnifiedPSD.GraphPentagon
