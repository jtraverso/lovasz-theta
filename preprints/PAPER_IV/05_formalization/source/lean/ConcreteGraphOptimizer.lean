import BookPaddedOptimizer
import TriangleFreeConcreteOutput
import ComputedGraphRecovery
import GraphSelectedPayload

/-! # Concrete graph optimization with rational squared output

The graph input determines every block, local model, rational oracle,
selected state, and squared coordinate. Real supported correlation matrices
appear only as witnesses in the correctness theorem.
-/

open scoped BigOperators

namespace UnifiedPSD.ConcreteGraphOptimizer

open GraphClassAlgorithm GraphComputedFastDP ComputableLocalModel
open ComputableBlockEnumeration FiniteBlockDecomposition GraphSelectedValue
open GraphAllocation GraphRationality GraphBlockGraphs BlockAllocationStates

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

structure LocalOutput (n : ℕ) where
  value : ℚ
  squares : Matrix (Fin n) (Fin n) ℚ

/-- A total rational local routine. Its meaningful inputs are selected
subsets of a computed block; all validation tests are executable. -/
def evaluateLocal (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B S : Finset (Fin n)) : LocalOutput n :=
  if hB : B ∈ computedBlocks G Finset.univ then
    if hSB : S ⊆ B then
      match selectModel G B (permitted_of_input G hG hB) with
      | .book _ _ hb =>
        ⟨BookPaddedOptimizer.value G w hb S hSB,
          BookPaddedOptimizer.squaredMatrix G w hb S hSB⟩
      | .triangleFree _ =>
        ⟨TriangleFreeConcreteOutput.value G w S,
          TriangleFreeConcreteOutput.squaredMatrix G w S⟩
    else ⟨0,1⟩
  else ⟨0,1⟩

def localValue (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B S : Finset (Fin n)) : ℚ := (evaluateLocal G w hG B S).value

def localSquares (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℚ := (evaluateLocal G w hG B S).squares

theorem localValue_correct (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) (hB : B ∈ blocks G Finset.univ)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (localValue G w hG B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  have hBc : B ∈ computedBlocks G Finset.univ := by rwa [computedBlocks_eq]
  simp only [localValue,evaluateLocal,dite_eq_left hBc,dite_eq_left hSB]
  cases selectModel G B (permitted_of_input G hG hBc) with
  | book a b hb => exact BookPaddedOptimizer.value_eq_selectedValue G w hb S hSB
  | triangleFree ht => exact TriangleFreeConcreteOutput.value_eq_selectedValue G w ht S hSB

theorem localOutput_correct (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (B : Finset (Fin n)) (hB : B ∈ blocks G Finset.univ)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation (blockGraph G S) R ∧
      (∀ u v,R u v ^ 2 = (localSquares G w hG B S u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (localValue G w hG B S : ℝ) := by
  have hBc : B ∈ computedBlocks G Finset.univ := by rwa [computedBlocks_eq]
  simp only [localValue,localSquares,evaluateLocal,dite_eq_left hBc,dite_eq_left hSB]
  cases selectModel G B (permitted_of_input G hG hBc) with
  | book a b hb => exact BookPaddedOptimizer.localOutput_correct G w hb S hSB
  | triangleFree ht => exact TriangleFreeConcreteOutput.localOutput_correct G w S

structure Output (n : ℕ) where
  value : ℚ
  squares : Matrix (Fin n) (Fin n) ℚ
  selection : Selection (Fin n)

/-- No real matrix and no numerical oracle are arguments of this program. -/
def optimize (w : G.edgeSet → ℚ) (hG : classTest G = true) : Output n :=
  let result := ComputedGraphRecovery.recover G w hG (localValue G w hG)
  ⟨result.1,GraphSelectedPayload.assemble G result.2 (localSquares G w hG),result.2⟩

theorem optimize_correct (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    let result := optimize G w hG
    Feasible (blocks G Finset.univ) result.selection ∧
    phi G (fun e => (w e : ℝ)) = (result.value : ℝ) ∧
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation G R ∧
      (∀ u v,R u v ^ 2 = (result.squares u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (result.value : ℝ) := by
  have hr := ComputedGraphRecovery.recover_correct G w hG (localValue G w hG)
    (localValue_correct G w hG)
  obtain ⟨R,hR,hz,hval⟩ := GraphSelectedPayload.assemble_correct G w
    (ComputedGraphRecovery.recover G w hG (localValue G w hG)).2 hr.1
    (localValue G w hG) (localSquares G w hG) (localOutput_correct G w hG)
  refine ⟨hr.1,hr.2.2,R,hR,hz,?_⟩
  rw [hr.2.1] at hval
  exact hval

/-- The optional front end accepts exactly the graph class proved by
the block recognizer. -/
def checked (w : G.edgeSet → ℚ) : Option (Output n) :=
  if hG : classTest G = true then some (optimize G w hG) else none

theorem checked_isSome (w : G.edgeSet → ℚ) :
    (checked G w).isSome = classTest G := by
  unfold checked
  split_ifs with hG
  · simp only [Option.isSome_some,hG]
  · simp only [Option.isSome_none]
    exact (Bool.eq_false_iff.mpr hG).symm

theorem checked_correct (w : G.edgeSet → ℚ) (result : Output n)
    (hout : checked G w = some result) :
    Feasible (blocks G Finset.univ) result.selection ∧
    phi G (fun e => (w e : ℝ)) = (result.value : ℝ) ∧
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation G R ∧
      (∀ u v,R u v ^ 2 = (result.squares u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (result.value : ℝ) := by
  unfold checked at hout
  split_ifs at hout with hG
  · cases Option.some.inj hout
    exact optimize_correct G w hG

end UnifiedPSD.ConcreteGraphOptimizer
