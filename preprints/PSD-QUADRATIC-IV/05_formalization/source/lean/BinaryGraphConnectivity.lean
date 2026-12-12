import BinaryResidualIteration
import GraphResidualConnectivity

/-! # Binary polynomial-time graph connectivity

The input stores the binary rational adjacency matrix and two binary vertex
indices. Zero-flow construction, path search, lookup, and acceptance are
all implemented by verified polynomial-time word machines.
-/

namespace UnifiedPSD.BinaryGraphConnectivity

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryResidualTable

variable {n : ℕ}

instance (c : Fin n → Fin n → ℚ) : DecidableRel (fun a b => (0 : ℚ) < c a b) :=
  fun a b => inferInstanceAs (Decidable ((0 : ℚ) < c a b))

def input (c : Fin n → Fin n → ℚ) (u v : Fin n) : Word :=
  pairBits (RationalMatrix.encode c,pairBits (vertexCode u,vertexCode v))

def matrixWord : Word → Word := extractPrefix
def sourceWord : Word → Word := extractPrefix ∘ discardPrefix
def targetWord : Word → Word := discardPrefix ∘ discardPrefix

noncomputable def matrixWord_computes : PolyComputes matrixWord := extractPrefix_computes
noncomputable def sourceWord_computes : PolyComputes sourceWord :=
  discardPrefix_computes.comp extractPrefix_computes
noncomputable def targetWord_computes : PolyComputes targetWord :=
  discardPrefix_computes.comp discardPrefix_computes

noncomputable def dimensionWord (x : Word) : Word :=
  BinaryResidualIteration.listRuler (matrixWord x)
noncomputable def dimensionWord_computes : PolyComputes dimensionWord :=
  matrixWord_computes.comp BinaryResidualIteration.listRuler_computes

theorem dimensionWord_input (c : Fin n → Fin n → ℚ) (u v : Fin n) :
    dimensionWord (input c u v) = List.replicate n true := by
  simp only [dimensionWord,matrixWord,input,extractPrefix_pairBits,RationalMatrix.encode,
    BinaryResidualIteration.listRuler_encode,List.length_ofFn]

noncomputable def zeroMatrixWord (x : Word) : Word :=
  repeatWords (pairBits (dimensionWord x,BinaryEllipsoidInitial.zeroVector (dimensionWord x)))
noncomputable def zeroMatrixWord_computes : PolyComputes zeroMatrixWord :=
  (dimensionWord_computes.pair
    (dimensionWord_computes.comp BinaryEllipsoidInitial.zeroVector_computes)).comp repeatWords_computes

theorem zeroMatrixWord_input (c : Fin n → Fin n → ℚ) (u v : Fin n) :
    zeroMatrixWord (input c u v) = RationalMatrix.encode (fun _ : Fin n => fun _ : Fin n => (0 : ℚ)) := by
  simp only [zeroMatrixWord,dimensionWord_input,BinaryEllipsoidInitial.zeroVector_replicate,
    repeatWords_ofFn,RationalMatrix.encode]
  rfl

noncomputable def searchInput (x : Word) : Word :=
  pairBits (matrixWord x,pairBits (zeroMatrixWord x,sourceWord x))
noncomputable def searchInput_computes : PolyComputes searchInput :=
  matrixWord_computes.pair (zeroMatrixWord_computes.pair sourceWord_computes)

theorem searchInput_input (c : Fin n → Fin n → ℚ) (u v : Fin n) :
    searchInput (input c u v) = BinaryResidualIteration.input c (fun _ _ => 0) u := by
  unfold searchInput
  rw [zeroMatrixWord_input]
  simp only [matrixWord,sourceWord,input,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,BinaryResidualIteration.input]

noncomputable def searchWord : Word → Word := BinaryResidualIteration.run ∘ searchInput
noncomputable def searchWord_computes : PolyComputes searchWord :=
  searchInput_computes.comp BinaryResidualIteration.run_computes

noncomputable def pathWord (x : Word) : Word :=
  Lookup.run (pairBits (targetWord x,BinaryResidualTable.paths (searchWord x)))
noncomputable def pathWord_computes : PolyComputes pathWord :=
  (targetWord_computes.pair (searchWord_computes.comp BinaryResidualTable.paths_computes)).comp
    Lookup.run_computes

theorem pathWord_input (c : Fin n → Fin n → ℚ) (u v : Fin n) :
    pathWord (input c u v) =
      pathCode (ResidualSearch.search (fun a b => (0 : ℚ) < c a b) u n v) := by
  unfold pathWord searchWord
  rw [Function.comp_apply,searchInput_input,BinaryResidualIteration.run_input]
  simp only [targetWord,input,discardPrefix_pairBits,Function.comp_apply,
    BinaryResidualTable.paths_pack,tableCode,vertexCode,lookup_ofFn]

noncomputable def run (x : Word) : Word := if pathWord x = [] then [false] else [true]
noncomputable def run_computes : PolyComputes run := by
  have h := (pathWord_computes.comp isEmpty_computes).cond
    (const_computes [false]) (const_computes [true])
  change PolyComputes (fun x => if pathWord x = [] then [false] else [true])
  simpa only [Function.comp_def,decide_eq_true_eq] using h

theorem run_input (c : Fin n → Fin n → ℚ) (u v : Fin n) :
    run (input c u v) =
      [(ResidualSearch.search (fun a b => (0 : ℚ) < c a b) u n v).isSome] := by
  simp only [run,pathWord_input]
  cases ResidualSearch.search (fun a b => (0 : ℚ) < c a b) u n v <;>
    simp [pathCode,Find.optionEncode]

theorem run_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    run (input (GraphResidualConnectivity.capacity G) u v) =
      [FiniteConnectivityAlgorithm.connectedTest G u v] := by
  have h := run_input (fun i j => GraphResidualConnectivity.capacity G i j) u v
  simpa only [GraphResidualConnectivity.connected_residual,GraphResidualConnectivity.connected_eq]
    using h

theorem graph_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    run (input (GraphResidualConnectivity.capacity G) u v) = [true] ↔ G.Reachable u v := by
  rw [run_graph G u v]
  simp only [List.singleton_inj,FiniteConnectivityAlgorithm.connectedTest_eq_true]

end UnifiedPSD.BinaryGraphConnectivity
