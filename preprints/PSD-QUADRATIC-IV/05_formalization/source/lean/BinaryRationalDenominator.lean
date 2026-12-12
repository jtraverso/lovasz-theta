import BinaryWordDedup
import CommonDenominatorBounds
import OAI.Combinatorics.KMedianRecovery.Encoding.Encode3

/-! # The exact common denominator of distinct rational input values

Canonical binary rational words are deduplicated by a verified machine.
The denominator product equals the existing finite-set denominator exactly,
including repeated values and the empty input. No numeric-size loop is used.
-/

namespace UnifiedPSD.BinaryRationalDenominator

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryWordDedup CommonDenominatorBounds

abbrev Word := List Bool
attribute [local irreducible] WordList.mapWith BinaryWordDedup.run NaturalArray.productWords

theorem rational_code_injective : Function.Injective BinaryRational.encode := by
  intro a b h
  have he := congrArg BinaryRational.decode h
  simpa only [BinaryRational.decode_encode] using he

noncomputable def denominatorItem : Word → Word := BinaryRational.denominator ∘ discardPrefix
noncomputable def denominatorItem_computes : PolyComputes denominatorItem :=
  discardPrefix_computes.comp BinaryRational.denominator_computes

noncomputable def denominatorList (x : Word) : Word :=
  mapWith denominatorItem (pairBits ([],BinaryWordDedup.run x))
noncomputable def denominatorList_computes : PolyComputes denominatorList :=
  ((const_computes []).pair BinaryWordDedup.run_computes).comp
    (mapWith_computes denominatorItem_computes)

theorem denominatorList_input (xs : List ℚ) :
    denominatorList (RationalArray.encode xs) = NaturalArray.encode ((dedup xs).map Rat.den) := by
  rw [denominatorList,RationalArray.encode,BinaryWordDedup.run_map _ rational_code_injective]
  simp only [mapWith_encode,List.map_map,denominatorItem,
    discardPrefix_pairBits,BinaryRational.denominator_encode,NaturalArray.encode,Function.comp_def]

noncomputable def run : Word → Word := NaturalArray.productWords ∘ denominatorList
noncomputable def run_computes : PolyComputes run :=
  denominatorList_computes.comp NaturalArray.productWords_computes

theorem run_input (xs : List ℚ) :
    run (RationalArray.encode xs) = (commonDenominator xs.toFinset).bits := by
  rw [run,Function.comp_apply,denominatorList_input,NaturalArray.productWords_encode,
    ← List.prod_toFinset Rat.den (dedup_nodup xs),dedup_toFinset]
  rfl

def matrixEntries {n : ℕ} (A : Fin n → Fin n → ℚ) : List ℚ :=
  (List.ofFn (fun i => List.ofFn (fun j => A i j))).flatten

theorem flatten_matrix {n : ℕ} (A : Fin n → Fin n → ℚ) :
    BinaryWordLists.flatten (RationalMatrix.encode A) = RationalArray.encode (matrixEntries A) := by
  simp only [RationalMatrix.encode,RationalMatrix.rowEncode_eq]
  have h : (List.ofFn (fun i : Fin n => encode (List.ofFn (fun j => BinaryRational.encode (A i j))))) =
      (List.ofFn (fun i : Fin n => List.ofFn (fun j => BinaryRational.encode (A i j)))).map encode := by
    rw [List.map_ofFn]
    rfl
  rw [h,BinaryWordLists.flatten_lists]
  simp only [matrixEntries,RationalArray.encode,List.map_flatten,List.map_ofFn,Function.comp_def]

noncomputable def matrixRun : Word → Word := run ∘ BinaryWordLists.flatten
noncomputable def matrixRun_computes : PolyComputes matrixRun :=
  BinaryWordLists.flatten_computes.comp run_computes

theorem matrixRun_input {n : ℕ} (A : Fin n → Fin n → ℚ) :
    matrixRun (RationalMatrix.encode A) = (commonDenominator (matrixEntries A).toFinset).bits := by
  rw [matrixRun,Function.comp_apply,flatten_matrix,run_input]

end UnifiedPSD.BinaryRationalDenominator
