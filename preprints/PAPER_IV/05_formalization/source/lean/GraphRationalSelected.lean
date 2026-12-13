import GraphAllocationStateIdentity
import GraphRationalOptimizer

/-! # Rational squared-coordinate backtracking through selected blocks -/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalSelected

open GraphAllocation GraphRationality GraphRationalOptimizer GraphRationalityRestriction
open GraphRationalityAllocation GraphSelectedValue GraphAllocationStateIdentity
open GraphBlockGraphs GraphPoissonAllocation BlockAllocationStates FiniteBlockDecomposition
open EdgeLawTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem rationalSquares_mask (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (hq : RationalSquares R) (S : Finset V) :
    RationalSquares (correlationMask R S) := by
  intro u v
  by_cases huv : u = v
  · subst v
    exact ⟨1,by simp [(correlationMask_supported G R hR S).2.1]⟩
  · rw [correlationMask_entry R S huv]
    split_ifs
    · exact hq u v
    · exact ⟨0,by norm_num⟩

/-- Zero extension and masking preserve the actual rational optimizer,
including all squared coordinates, on every selected vertex set. -/
theorem rationalOptimizers_selected (hG : RationalOptimizers G) (S : Finset V) :
    RationalOptimizers (blockGraph G S) := by
  intro w
  let f := subgraphEdgeEmbedding (blockGraph_le G S)
  obtain ⟨R,hR,hq,hval⟩ := hG (extendRational f w)
  have heq (T : Matrix V V ℝ) :
      objective G (fun e => (extendRational f w e : ℝ)) T =
        objective (blockGraph G S) (fun e => (w e : ℝ)) T := by
    rw [cast_extendRational]
    exact objective_extendByZero G (blockGraph_le G S) _ T
  refine ⟨correlationMask R S,correlationMask_supported G R hR S,
    rationalSquares_mask G R hR hq S,?_⟩
  symm
  apply phi_eq_of_maximizer (blockGraph G S) _ _ (correlationMask_supported G R hR S)
  intro T hT
  rw [objective_mask_eq,← heq,← heq,hval]
  exact objective_le_phi G _ T (supported_global_of_block G S T hT)

theorem rational_selected_attained (hG : RationalOptimizers G)
    (w : G.edgeSet → ℚ) (S : Finset V) :
    ∃ R : Matrix V V ℝ,SupportedCorrelation (blockGraph G S) R ∧ RationalSquares R ∧
      objective G (fun e => (w e : ℝ)) R = selectedValue G (fun e => (w e : ℝ)) S := by
  obtain ⟨R,hR,hq,hvalue⟩ := rationalOptimizers_selected G hG S
    (fun e => w (subgraphEdgeEmbedding (blockGraph_le G S) e))
  refine ⟨R,hR,hq,?_⟩
  rw [objective_restrict_of_supported G (blockGraph_le G S) R hR]
  exact hvalue

/-- The actual selected sets returned by the dynamic program can be
realized by a rational squared-coordinate global optimum. The matrix is
the categorical direct sum of the selected local realizations. -/
theorem rational_selected_state_realization (hG : RationalOptimizers G)
    (w : G.edgeSet → ℚ) (s : Selection V)
    (hs : Feasible (blocks G Finset.univ) s) :
    ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧ RationalSquares R ∧
      objective G (fun e => (w e : ℝ)) R =
        ∑ B ∈ blocks G Finset.univ,selectedValue G (fun e => (w e : ℝ)) (s B) := by
  classical
  have hex (B : BlockIndex G) := rational_selected_attained G hG w (s B.val)
  choose R hR hq hvalue using hex
  have hRB (B : BlockIndex G) : SupportedCorrelation (blockGraph G B.val) (R B) := by
    refine ⟨(hR B).1,(hR B).2.1,?_⟩
    intro u v huv hn
    apply (hR B).2.2 u v huv
    intro ha
    exact hn ⟨ha.1,hs.1 B.val B.property ha.2.1,hs.1 B.val B.property ha.2.2⟩
  let choice := selectedOwner G s
  refine ⟨allocatedMatrix R choice,allocatedMatrix_supported G R
    (fun B => supported_global_of_block G B.val (R B) (hRB B)) choice,
    RationalSquares.allocated R hq choice,?_⟩
  rw [allocated_objective_eq_sum G (fun e => (w e : ℝ)) R hRB,
    ← Finset.sum_coe_sort (blocks G Finset.univ)
      (fun B : Finset V => selectedValue G (fun e => (w e : ℝ)) (s B))]
  apply Finset.sum_congr rfl
  intro B _
  rw [assigned_objective_eq_mask G (fun e => (w e : ℝ)) choice B (R B) (hRB B)]
  change objective G (fun e => (w e : ℝ))
    (correlationMask (R B) (choiceSet G (selectedOwner G s) B)) = _
  rw [owner_choiceSet G hs B,mask_eq_of_supported G _ _ (hR B),hvalue B]

end

end UnifiedPSD.GraphRationalSelected
