import GraphAllocationDP
import GraphRationalSelected
import BookGraphIsomorphism
import GraphTriangleFreeOracle

/-!
# Exact value and rational reconstruction for book/triangle-free blocks

The positive graph class supplies every optimizer hypothesis from actual
local graph theorems. This file proves correctness and output membership;
the finite evaluator and its binary cost are recorded separately.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphBookTriangleDP

open GraphAllocation GraphRationality GraphRationalOptimizer GraphBlockGraphs
open GraphSelectedValue GraphAllocationDP GraphRationalSelected
open ChordalBookStructure BookGraphIsomorphism FiniteBlockDecomposition
open BlockAllocationStates BlockAllocationDP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def BookOrTriangleFreeBlocks : Prop :=
  ∀ B ∈ blocks G Finset.univ,
    (∃ a b,BookOn G B a b) ∨ (blockGraph G B).CliqueFree 3

theorem rationalOptimizers_positive_class (hG : BookOrTriangleFreeBlocks G) :
    RationalOptimizers G := by
  classical
  apply rationalOptimizers_of_blocks
  intro B hB
  rcases hG B hB with ⟨a,b,hbook⟩ | ht
  · exact rationalOptimizers_blockGraph B
      (rationalOptimizers_iso (bookIso hbook).symm rationalOptimizers_book)
  · exact GraphTriangleFreeOracle.rationalOptimizers (blockGraph G B) ht

theorem universallyRational_positive_class (hG : BookOrTriangleFreeBlocks G) :
    UniversallyRational G := (rationalOptimizers_positive_class G hG).universallyRational

/-- Actual PSD optimization, the derived schedule, selected-set
backtracking, and rational squared output all agree on the positive class. -/
theorem exact_value_and_backtracking (hG : BookOrTriangleFreeBlocks G)
    (w : G.edgeSet → ℚ) :
    ∃ schedule : Schedule (blocks G Finset.univ),
      schedule.length = (blocks G Finset.univ).card ∧
      ∃ localValue : Finset V → Finset V → ℚ,
        (∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
          (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) ∧
        ∃ s : Selection V,Feasible (blocks G Finset.univ) s ∧
          (∑ B ∈ blocks G Finset.univ,localValue B (s B)) =
            run schedule localValue (fun _ => 0) (fun _ => 0) ∧
          ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧ RationalSquares R ∧
            objective G (fun e => (w e : ℝ)) R =
              ∑ B ∈ blocks G Finset.univ,selectedValue G (fun e => (w e : ℝ)) (s B) ∧
            objective G (fun e => (w e : ℝ)) R =
              (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) ∧
            phi G (fun e => (w e : ℝ)) =
              (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) := by
  have hrat := rationalOptimizers_positive_class G hG
  obtain ⟨schedule⟩ := exists_schedule (blocks G Finset.univ) (Finset.Subset.refl _)
  obtain ⟨localValue,hlocal⟩ := exists_rational_local_table G hrat.universallyRational w
  obtain ⟨⟨s,hs,he⟩,_⟩ := run_zero_correct schedule localValue
  obtain ⟨R,hR,hq,hval⟩ := rational_selected_state_realization G hrat w s hs
  refine ⟨schedule,schedule.length_eq_card,localValue,hlocal,s,hs,he,R,hR,hq,hval,?_,
    phi_eq_run G (fun e => (w e : ℝ)) schedule localValue hlocal⟩
  rw [hval,← he,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro B hB
  exact (hlocal B hB (s B) (hs.1 B hB)).symm

end

end UnifiedPSD.GraphBookTriangleDP
