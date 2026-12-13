import BinaryBlockEnumeration
import BinaryGraphRecognition
import GraphClassAlgorithm

/-! # Exact graph-class recognition by a polynomial binary machine

All canonical blocks are tested through their n² candidate-mask table.
Repeated candidates do not change an all-test; empty inactive slots are
permitted because the empty graph is triangle-free.
-/

namespace UnifiedPSD.BinaryGraphClassRecognition

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask GraphLocalRecognition

attribute [local irreducible] BinaryBlockEnumeration.flat BinaryGraphRecognition.permitted
  WordList.Find.run

variable {n : ℕ}

noncomputable def query (x : Word) : Bool := BinaryGraphRecognition.permitted
  (pairBits (extractPrefix (extractPrefix x),discardPrefix x))
noncomputable def query_computes : PolyComputes (fun x => [query x]) :=
  ((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp
    BinaryGraphRecognition.permitted_computes

theorem query_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S B : Finset (Fin n)) :
    query (pairBits (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S,maskCode B)) =
      permittedTest G B := by
  simp only [query,BinaryGraphMask.input,extractPrefix_pairBits,discardPrefix_pairBits]
  exact BinaryGraphRecognition.permitted_graph G B

noncomputable def run (x : Word) : Bool :=
  all query (pairBits (x,BinaryBlockEnumeration.flat x))
noncomputable def run_computes : PolyComputes (fun x => [run x]) :=
  (id_computes.pair BinaryBlockEnumeration.flat_computes).comp (all_computes query_computes)

theorem run_candidates (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    run (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S) =
      (BinaryBlockEnumeration.candidateList G S).all (permittedTest G) := by
  rw [run,BinaryBlockEnumeration.flat_input,all_encode,List.all_map]
  apply List.all_congr rfl
  intro B
  exact query_input G S B

theorem permitted_empty (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    permittedTest G ∅ = true := by
  have ht : triangleFreeTest G ∅ = true := by
    rw [triangleFreeTest,FiniteBoolTests.all_eq_true]
    simp
  simp only [permittedTest,ht,Bool.or_true]

theorem run_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    run (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) Finset.univ) =
      GraphClassAlgorithm.classTest G := by
  apply Bool.eq_iff_iff.mpr
  rw [run_candidates,GraphClassAlgorithm.classTest,FiniteBoolTests.all_eq_true,List.all_eq_true]
  constructor
  · intro h B hB
    have hc : B ∈ ListBlockSchedule.family (BinaryBlockEnumeration.candidateList G Finset.univ) := by
      rw [BinaryBlockEnumeration.candidate_family]
      exact hB
    exact h B (List.mem_toFinset.mp (Finset.mem_erase.mp hc).2)
  · intro h B hB
    by_cases he : B = ∅
    · subst B
      exact permitted_empty G
    · apply h B
      rw [←BinaryBlockEnumeration.candidate_family]
      exact Finset.mem_erase.mpr ⟨he,List.mem_toFinset.mpr hB⟩

theorem run_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    run (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) Finset.univ) = true ↔
      GraphBookTriangleDP.BookOrTriangleFreeBlocks G := by
  rw [run_input,GraphClassAlgorithm.classTest_eq_true]

end UnifiedPSD.BinaryGraphClassRecognition
