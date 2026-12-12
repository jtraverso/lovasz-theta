import BinaryGlobalAllocation
import BinaryLocalSemantics
import BinaryTriangleOracle
import BinaryGraphClassRecognition

/-! # Closed polynomial binary optimizer for book/triangle-free block graphs

The input is only the zero-one adjacency matrix and the signed rational
weight matrix. Every numerical subprogram is fixed here. The returned word
contains the optimum, its rational squared matrix, and the recovered block
assignment. Real supported correlation matrices occur only in correctness.
-/

namespace UnifiedPSD.BinaryGraphOptimizer

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open FiniteBlockDecomposition GraphAllocation GraphRationality
open MaterializedAllocationDriver BlockAllocationStates

abbrev Word := List Bool

attribute [local irreducible] BinaryGlobalAllocation.run
  BinaryLocalDispatch.select BinaryLocalDispatch.value BinaryLocalDispatch.squares
  BinaryTriangleOracle.select BinaryTriangleOracle.value BinaryTriangleOracle.squares

/-- All local machines are concrete; no optimization oracle is an argument. -/
noncomputable def run : Word → Word := BinaryGlobalAllocation.run
  (BinaryLocalDispatch.select BinaryTriangleOracle.select)
  (BinaryLocalDispatch.value BinaryTriangleOracle.value)
  (BinaryLocalDispatch.squares BinaryTriangleOracle.squares)

noncomputable def run_computes : PolyComputes run :=
  BinaryGlobalAllocation.run_computes
    (BinaryLocalDispatch.select_computes BinaryTriangleOracle.select_computes)
    (BinaryLocalDispatch.value_computes BinaryTriangleOracle.value_computes)
    (BinaryLocalDispatch.squares_computes BinaryTriangleOracle.squares_computes)

/-- The polynomial bound is on the actual binary Turing-machine runtime. -/
noncomputable def run_tm2 : Turing.TM2ComputableInPolyTime id id run :=
  run_computes.toTM2

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)

theorem run_correct (hG : GraphClassAlgorithm.classTest G = true) :
    ∃ (result : ℚ × ReplayState (Fin n)) (Q : Matrix (Fin n) (Fin n) ℚ),
      run (BinaryGlobalAllocation.input G w) = BinaryGlobalAllocation.outputCode result Q ∧
      Feasible (blocks G Finset.univ) (lookup result.2.table) ∧
      phi G (fun e => (w e : ℝ)) = (result.1 : ℝ) ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
        (∀ u v,R u v^2 = (Q u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (result.1 : ℝ) := by
  apply BinaryGlobalAllocation.run_correct G w hG
    (BinaryLocalDispatch.select BinaryTriangleOracle.select)
    (BinaryLocalDispatch.value BinaryTriangleOracle.value)
    (BinaryLocalDispatch.squares BinaryTriangleOracle.squares)
    (BinaryLocalSemantics.selector G w (BinaryTriangleOracle.selector G w))
    (BinaryLocalSemantics.localValue G w (BinaryTriangleOracle.localValue G w))
    (BinaryLocalSemantics.localSquares G w (BinaryTriangleOracle.localSquares G w))
  · exact BinaryLocalSemantics.selector_contract G w _ _
      (BinaryTriangleOracle.selector_contract G w)
  · exact BinaryLocalSemantics.value_contract G w _ _
      (BinaryTriangleOracle.value_contract G w)
  · exact BinaryLocalSemantics.squares_contract G w _ _
      (BinaryTriangleOracle.squares_contract G w)
  · apply BinaryLocalSemantics.localValue_correct G w hG
    intro B _ htf S hSB
    exact BinaryTriangleOracle.localValue_correct G w htf S hSB
  · apply BinaryLocalSemantics.selector_correct G w hG
    intro B _ htf p hp t F0 F1 hfree
    exact BinaryTriangleOracle.selector_correct G w htf p hp t F0 F1 hfree
  · apply BinaryLocalSemantics.localOutput_correct G w hG
    intro B _ _ S _
    exact BinaryTriangleOracle.localOutput_correct G w B S

noncomputable def recognize (x : Word) : Bool :=
  BinaryGraphClassRecognition.run (BinaryGlobalAllocation.scheduleInput x)
noncomputable def recognize_computes : PolyComputes (fun x => [recognize x]) :=
  BinaryGlobalAllocation.scheduleInput_computes.comp BinaryGraphClassRecognition.run_computes

theorem recognize_input : recognize (BinaryGlobalAllocation.input G w) =
    GraphClassAlgorithm.classTest G := by
  rw [recognize,BinaryGlobalAllocation.scheduleInput_input,BinaryGraphClassRecognition.run_input]

theorem recognize_correct : recognize (BinaryGlobalAllocation.input G w) = true ↔
    GraphBookTriangleDP.BookOrTriangleFreeBlocks G := by
  rw [recognize_input,GraphClassAlgorithm.classTest_eq_true]

/-- A total class-checking front end, with an explicit success tag. -/
noncomputable def checked (x : Word) : Word :=
  if recognize x then pairBits ([true],run x) else []
noncomputable def checked_computes : PolyComputes checked :=
  recognize_computes.cond ((const_computes [true]).pair run_computes) (const_computes [])

theorem checked_input : checked (BinaryGlobalAllocation.input G w) =
    if GraphClassAlgorithm.classTest G then
      pairBits ([true],run (BinaryGlobalAllocation.input G w)) else [] := by
  rw [checked,recognize_input]

theorem checked_correct (hG : GraphClassAlgorithm.classTest G = true) :
    ∃ (result : ℚ × ReplayState (Fin n)) (Q : Matrix (Fin n) (Fin n) ℚ),
      checked (BinaryGlobalAllocation.input G w) =
        pairBits ([true],BinaryGlobalAllocation.outputCode result Q) ∧
      Feasible (blocks G Finset.univ) (lookup result.2.table) ∧
      phi G (fun e => (w e : ℝ)) = (result.1 : ℝ) ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
        (∀ u v,R u v^2 = (Q u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (result.1 : ℝ) := by
  obtain ⟨result,Q,he,hrest⟩ := run_correct G w hG
  refine ⟨result,Q,?_,hrest⟩
  rw [checked_input,hG,ite_eq_left rfl,he]

end UnifiedPSD.BinaryGraphOptimizer
