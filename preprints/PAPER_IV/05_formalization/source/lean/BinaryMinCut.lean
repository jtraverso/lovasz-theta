import BinaryScalingMachine
import BinaryGraphMask

/-! # Exact binary min-cut machine

The machine computes the full scaling flow, searches its residual graph and
materializes the reached-vertex mask. Its output is the exact cut used by the
existing terminal and odd-cut routines.
-/

namespace UnifiedPSD.BinaryMinCut

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryResidualTable (Word tableCode pathCode)
open BinaryGraphMask (maskCode)

attribute [local irreducible] WordList.mapWith BinaryScalingMachine.run BinaryResidualIteration.run

noncomputable def present (x : Word) : Bool := decide (discardPrefix x ≠ [])
noncomputable def present_computes : PolyComputes (fun x => [present x]) := by
  have h := BinaryFiniteBool.not_computes (discardPrefix_computes.comp isEmpty_computes)
  simpa only [present, Function.comp_def, ← decide_not] using h

noncomputable def reached (x : Word) : Word := mapWith (fun y => [present y]) (pairBits ([], x))
noncomputable def reached_computes : PolyComputes reached :=
  ((const_computes []).pair id_computes).comp (mapWith_computes present_computes)

theorem reached_tableCode {n : ℕ} (p : ResidualSearch.Table n) :
    reached (tableCode p) = maskCode (ResidualSearch.reached p) := by
  simp only [reached, tableCode, mapWith_ofFn, maskCode]
  congr 1
  apply congrArg List.ofFn
  funext v
  simp only [present, discardPrefix_pairBits, ResidualSearch.mem_reached]
  cases p v <;> simp [pathCode, Find.optionEncode]

noncomputable def searchInput (x : Word) : Word :=
  pairBits (BinaryScalingStep.capacity x, pairBits (BinaryScalingMachine.run x, BinaryScalingStep.source x))
noncomputable def searchInput_computes : PolyComputes searchInput :=
  BinaryScalingStep.capacity_computes.pair
    (BinaryScalingMachine.run_computes.pair BinaryScalingStep.source_computes)

noncomputable def run (x : Word) : Word :=
  reached (BinaryResidualTable.paths (BinaryResidualIteration.run (searchInput x)))
noncomputable def run_computes : PolyComputes run :=
  ((searchInput_computes.comp BinaryResidualIteration.run_computes).comp
    BinaryResidualTable.paths_computes).comp reached_computes

theorem searchInput_input {n : ℕ} (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    searchInput (BinaryScalingStep.input c a z) = BinaryResidualIteration.input
      (fun i j => (c i j : ℚ)) (fun i j => (BinaryCapacityScaling.maxFlow c a z i j : ℚ)) a := by
  unfold searchInput
  rw [BinaryScalingStep.capacity_input, BinaryScalingMachine.run_input, BinaryScalingStep.source_input]
  rfl

private theorem search_relation {n : ℕ} (R S : Fin n → Fin n → Prop)
    [dR : DecidableRel R] [dS : DecidableRel S] (h : R = S) (a : Fin n) (k : ℕ) :
    ResidualSearch.search R a k = ResidualSearch.search S a k := by
  cases h
  cases Subsingleton.elim dR dS
  rfl

theorem run_input {n : ℕ} (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    run (BinaryScalingStep.input c a z) = maskCode (BinaryCapacityScaling.minCut c a z) := by
  unfold run
  rw [searchInput_input, BinaryResidualIteration.run_input, BinaryResidualTable.paths_pack, reached_tableCode]
  rw [search_relation _ _ (BinaryFlowAugment.residual_cast c (BinaryCapacityScaling.maxFlow c a z)) a n]
  rfl

end UnifiedPSD.BinaryMinCut
