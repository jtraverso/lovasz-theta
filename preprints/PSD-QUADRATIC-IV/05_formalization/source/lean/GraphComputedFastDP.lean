import ComputableLocalModel
import GraphClassAlgorithm
import BookFastMessages
import TriangleFreeFastMessages
import BlockFastDP
import GraphBlockEdgePartition

/-!
# Fast DP with graph-derived models and a computed schedule

The executable dispatcher queries membership in `computedBlocks`, obtains
its model by the recognition tests, and computes the elimination schedule.
The triangle-free numerical routine remains an explicit implementation
parameter. The exact mathematical specialization below uses the proved
matching optimum, whose polynomial machine implementation is still a
separate obligation. No complexity theorem is asserted here.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphComputedFastDP

open GraphClassAlgorithm ComputableBlockEnumeration ComputableLocalModel
open GraphLocalRecognition FiniteBlockDecomposition GraphBlockGraphs
open GraphAllocationDP GraphSelectedValue GraphRationality GraphAllocation
open BlockFastDP BlockAllocationDP AllocationMessages BookFastMessages
open TriangleFreeFastMessages GraphRationalOptimizer

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem permitted_of_input (hG : classTest G = true) {B : Finset V}
    (hB : B ∈ computedBlocks G Finset.univ) : permittedTest G B = true :=
  (FiniteBoolTests.all_eq_true _ _).mp hG B hB

/-- Executable dispatch. Neither a canonical-block membership oracle nor
local graph models are parameters. Numerical primitives are explicit. -/
def evaluateWith (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (triangleMessage : Evaluator V) : Evaluator V :=
  let computed := computedBlocks G Finset.univ
  fun B p hp t F0 F1 => if hB : B ∈ computed then
    match selectModel G B (permitted_of_input G hG hB) with
    | .book a b _ => fastBlockMessage a b B p t (localValue B) F0 F1
    | .triangleFree _ => triangleMessage B p hp t F0 F1
  else 0

/-- Executable assembly with the graph-derived elimination schedule. -/
def runWithComputed (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (triangleMessage : Evaluator V) : ℚ :=
  runWith (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
    (evaluateWith G hG localValue triangleMessage)
    (fun _ => 0) (fun _ => 0)

/-- An executable entry point on unchecked graph input. Failure means the
actual computed block tests reject the required graph class. -/
def checkedRun (localValue : Finset V → Finset V → ℚ)
    (triangleMessage : Evaluator V) : Option ℚ :=
  if hG : classTest G = true then
    some (runWithComputed G hG localValue triangleMessage)
  else none

theorem checkedRun_of_test (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ) (triangleMessage : Evaluator V) :
    checkedRun G localValue triangleMessage =
      some (runWithComputed G hG localValue triangleMessage) := by
  simp only [checkedRun,dite_eq_left hG]

@[simp] theorem checkedRun_isSome
    (localValue : Finset V → Finset V → ℚ) (triangleMessage : Evaluator V) :
    (checkedRun G localValue triangleMessage).isSome = classTest G := by
  unfold checkedRun
  split_ifs with hG
  · simp only [Option.isSome_some,hG]
  · simp only [Option.isSome_none]
    exact (Bool.eq_false_iff.mpr hG).symm

theorem evaluateWith_correct (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (triangleMessage : Evaluator V)
    (htriangle : ∀ B ∈ blocks G Finset.univ,(blockGraph G B).CliqueFree 3 →
      ∀ p (hp : p ∈ B) t F0 F1,(∀ v,F1 v ≤ F0 v) →
        triangleMessage B p hp t F0 F1 = blockMessage B p hp t (localValue B) F0 F1)
    {B : Finset V} (hB : B ∈ blocks G Finset.univ) (p : V) (hp : p ∈ B)
    (t : Bool) (F0 F1 : V → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    evaluateWith G hG localValue triangleMessage B p hp t F0 F1 =
      blockMessage B p hp t (localValue B) F0 F1 := by
  have hBc : B ∈ computedBlocks G Finset.univ := by rwa [computedBlocks_eq]
  simp only [evaluateWith,dite_eq_left hBc]
  cases selectModel G B (permitted_of_input G hG hBc) with
  | book a b hb =>
    exact fastBlockMessage_eq G (fun e => (w e : ℝ)) hb hp t (localValue B) F0 F1
      (hlocal B hB) hfree
  | triangleFree ht => exact htriangle B hB ht p hp t F0 F1 hfree

omit [DecidableRel G.Adj] in
theorem runWith_cast {A A' : Finset (Finset V)} (h : A = A') (schedule : Schedule A)
    (evaluate : Evaluator V) (F0 F1 : V → ℚ) :
    runWith (h ▸ schedule) evaluate F0 F1 = runWith schedule evaluate F0 F1 := by
  cases h
  rfl

/-- The implementation boundary is a local numerical routine, not an
assumed global optimum, model selection or block elimination schedule. -/
theorem runWithComputed_eq_run (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (triangleMessage : Evaluator V)
    (htriangle : ∀ B ∈ blocks G Finset.univ,(blockGraph G B).CliqueFree 3 →
      ∀ p (hp : p ∈ B) t F0 F1,(∀ v,F1 v ≤ F0 v) →
        triangleMessage B p hp t F0 F1 = blockMessage B p hp t (localValue B) F0 F1) :
    runWithComputed G hG localValue triangleMessage =
      run (canonicalSchedule G) localValue (fun _ => 0) (fun _ => 0) := by
  unfold runWithComputed
  rw [← runWith_cast (computedBlocks_eq G Finset.univ)
    (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)]
  apply runWith_eq_run (canonicalSchedule G) localValue
    (evaluateWith G hG localValue triangleMessage)
  · intro B hB p hp t F0 F1 hf
    exact evaluateWith_correct G w hG localValue hlocal triangleMessage htriangle
      hB p hp t F0 F1 hf
  · exact fun _ => le_rfl

/-- The fixed computed schedule makes at most two numerical queries per
original edge. This is a query count, not the cost of a matching call. -/
theorem computed_query_count :
    queryCount (canonicalSchedule G) ≤ 2 * Fintype.card G.edgeSet := by
  rw [queryCount_eq]
  exact Nat.mul_le_mul_left 2 (GraphBlockEdgePartition.blocks_finset_card_le_edges G)

/-- Mathematical exact matching specialization. Its `noncomputable`
modifier records the still-open executable matching implementation. -/
noncomputable def exactRun (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ) : ℚ :=
  runWithComputed G hG localValue
    (fun B p _ t F0 F1 => matchingBlockMessage G w B p t F0 F1)

theorem exactRun_eq_run (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    exactRun G w hG localValue =
      run (canonicalSchedule G) localValue (fun _ => 0) (fun _ => 0) := by
  apply runWithComputed_eq_run G w hG localValue hlocal
  intro B hB ht p hp t F0 F1 hf
  exact matchingBlockMessage_eq G w ht p hp t (localValue B) F0 F1 (hlocal B hB) hf

/-- No graph model or schedule is assumed in the exact global endpoint. -/
theorem phi_eq_exactRun (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    phi G (fun e => (w e : ℝ)) = (exactRun G w hG localValue : ℝ) := by
  rw [exactRun_eq_run G w hG localValue hlocal]
  exact phi_eq_run G (fun e => (w e : ℝ)) (canonicalSchedule G) localValue hlocal

/-- The numerical table and an attaining rational squared vector are
outputs for every input accepted by the computed class recognizer. -/
theorem exists_exact_optimum (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    ∃ localValue : Finset V → Finset V → ℚ,
      (∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
        (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) ∧
      ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧ RationalSquares R ∧
        objective G (fun e => (w e : ℝ)) R = (exactRun G w hG localValue : ℝ) ∧
        phi G (fun e => (w e : ℝ)) = (exactRun G w hG localValue : ℝ) := by
  obtain ⟨localValue,hlocal,_s,_hs,_hsval,R,hR,hq,_hval,hobj,_hphi⟩ :=
    exact_value_and_backtracking_from_test G hG w
  refine ⟨localValue,hlocal,R,hR,hq,?_,phi_eq_exactRun G w hG localValue hlocal⟩
  rw [exactRun_eq_run G w hG localValue hlocal]
  exact hobj

end UnifiedPSD.GraphComputedFastDP
