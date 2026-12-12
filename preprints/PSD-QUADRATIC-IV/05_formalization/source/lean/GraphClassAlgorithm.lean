import ComputableBlockSchedule
import GraphLocalRecognition
import GraphBookTriangleDP

/-!
# Recognition and a constructive schedule from the graph input

The Boolean recognizes the exact class of canonical blocks used by the
paper. Correctness and rational output follow from the actual graph
theorems. The schedule is computed, not supplied as an oracle.
-/

namespace UnifiedPSD.GraphClassAlgorithm

open FiniteBlockDecomposition ComputableBlockEnumeration ComputableBlockSchedule
open GraphLocalRecognition GraphBookTriangleDP GraphRationalOptimizer GraphRationality
open BlockAllocationDP

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Recognition by explicit block computation and finite local tests. -/
def classTest : Bool :=
  FiniteBoolTests.all (computedBlocks G Finset.univ) (permittedTest G)

@[simp] theorem classTest_eq_true :
    classTest G = true ↔ BookOrTriangleFreeBlocks G := by
  simp only [classTest,FiniteBoolTests.all_eq_true,computedBlocks_eq,
    permittedTest_eq_true,BookOrTriangleFreeBlocks]

theorem rationalOptimizers_of_test (h : classTest G = true) :
    RationalOptimizers G := rationalOptimizers_positive_class G ((classTest_eq_true G).mp h)

theorem universallyRational_of_test (h : classTest G = true) :
    UniversallyRational G := (rationalOptimizers_of_test G h).universallyRational

end UnifiedPSD.GraphClassAlgorithm

open scoped BigOperators

namespace UnifiedPSD.GraphClassAlgorithm

open FiniteBlockDecomposition ComputableBlockEnumeration ComputableBlockSchedule
open GraphLocalRecognition GraphBookTriangleDP GraphRationalOptimizer GraphRationality
open GraphAllocation GraphSelectedValue GraphAllocationDP GraphRationalSelected
open BlockAllocationStates BlockAllocationDP

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The computed schedule, transported to the canonical block type. -/
def canonicalSchedule : Schedule (blocks G Finset.univ) :=
  (computedBlocks_eq G Finset.univ) ▸ scheduleFromGraph G Finset.univ

theorem canonicalSchedule_length :
    (canonicalSchedule G).length = (blocks G Finset.univ).card :=
  Schedule.length_eq_card _

theorem canonicalSchedule_length_le :
    (canonicalSchedule G).length ≤ (Fintype.card V) ^ 2 := by
  rw [canonicalSchedule_length,← computedBlocks_eq G Finset.univ]
  simpa only [Finset.card_univ] using computedBlocks_card_le G Finset.univ

/-- The Boolean input check implies exact optimization and rational raw
image reconstruction for the fixed, computed elimination schedule.
The local rational table is an existence conclusion; this theorem does
not claim an encoded polynomial-time evaluator for its entries. -/
theorem exact_value_and_backtracking_from_test (hG : classTest G = true)
    (w : G.edgeSet → ℚ) :
    ∃ localValue : Finset V → Finset V → ℚ,
      (∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
        (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) ∧
      ∃ s : Selection V,Feasible (blocks G Finset.univ) s ∧
        (∑ B ∈ blocks G Finset.univ,localValue B (s B)) =
          run (canonicalSchedule G) localValue (fun _ => 0) (fun _ => 0) ∧
        ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧ RationalSquares R ∧
          objective G (fun e => (w e : ℝ)) R =
            ∑ B ∈ blocks G Finset.univ,selectedValue G (fun e => (w e : ℝ)) (s B) ∧
          objective G (fun e => (w e : ℝ)) R =
            (run (canonicalSchedule G) localValue (fun _ => 0) (fun _ => 0) : ℝ) ∧
          phi G (fun e => (w e : ℝ)) =
            (run (canonicalSchedule G) localValue (fun _ => 0) (fun _ => 0) : ℝ) := by
  have hrat := rationalOptimizers_of_test G hG
  obtain ⟨localValue,hlocal⟩ := exists_rational_local_table G hrat.universallyRational w
  obtain ⟨⟨s,hs,he⟩,_⟩ := run_zero_correct (canonicalSchedule G) localValue
  obtain ⟨R,hR,hq,hval⟩ := rational_selected_state_realization G hrat w s hs
  refine ⟨localValue,hlocal,s,hs,he,R,hR,hq,hval,?_,
    phi_eq_run G (fun e => (w e : ℝ)) (canonicalSchedule G) localValue hlocal⟩
  rw [hval,← he,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro B hB
  exact (hlocal B hB (s B) (hs.1 B hB)).symm

end UnifiedPSD.GraphClassAlgorithm
