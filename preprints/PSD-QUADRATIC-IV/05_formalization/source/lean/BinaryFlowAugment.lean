import BinaryResidualIteration
import BinaryPathFlow

/-! # Complete binary-machine flow augmentation

A verified residual search returns a path. Each matrix entry is then computed
from the old flow plus the verified signed path contribution, and both matrix
loops use the verified `mapWith` machine. The result is exactly the existing
unit augmenter on natural capacities and integer flows.
-/

namespace UnifiedPSD.BinaryFlowAugment

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryResidualTable (Word vertexCode pathCode tableCode)

attribute [local irreducible] WordList.mapWith WordList.Lookup.run WordList.Indices.run
  RationalMatrix.getEntry BinaryResidualIteration.run BinaryPathFlow.run BinaryRational.addWords

variable {n : ℕ}

def input (c b : Fin n → Fin n → ℚ) (a z : Fin n) : Word :=
  pairBits (vertexCode a, pairBits (vertexCode z, pairBits (RationalMatrix.encode c, RationalMatrix.encode b)))

def source : Word → Word := extractPrefix
def sink : Word → Word := extractPrefix ∘ discardPrefix
def matrixPart : Word → Word := discardPrefix ∘ discardPrefix
def capacity : Word → Word := extractPrefix ∘ matrixPart
def flow : Word → Word := discardPrefix ∘ matrixPart
noncomputable def source_computes : PolyComputes source := extractPrefix_computes
noncomputable def sink_computes : PolyComputes sink := discardPrefix_computes.comp extractPrefix_computes
noncomputable def matrixPart_computes : PolyComputes matrixPart := discardPrefix_computes.comp discardPrefix_computes
noncomputable def capacity_computes : PolyComputes capacity := matrixPart_computes.comp extractPrefix_computes
noncomputable def flow_computes : PolyComputes flow := matrixPart_computes.comp discardPrefix_computes

@[simp] theorem source_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) : source (input c b a z) = vertexCode a := by simp [source, input]
@[simp] theorem sink_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) : sink (input c b a z) = vertexCode z := by simp [sink, input]
@[simp] theorem capacity_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) : capacity (input c b a z) = RationalMatrix.encode c := by simp [capacity, matrixPart, input]
@[simp] theorem flow_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) : flow (input c b a z) = RationalMatrix.encode b := by simp [flow, matrixPart, input]

def searchInput (x : Word) : Word := pairBits (capacity x, pairBits (flow x, source x))
noncomputable def searchInput_computes : PolyComputes searchInput :=
  capacity_computes.pair (flow_computes.pair source_computes)
noncomputable def searched (x : Word) : Word := BinaryResidualTable.paths (BinaryResidualIteration.run (searchInput x))
noncomputable def searched_computes : PolyComputes searched :=
  (searchInput_computes.comp BinaryResidualIteration.run_computes).comp BinaryResidualTable.paths_computes
noncomputable def foundPath (x : Word) : Word := Lookup.run (pairBits (sink x, searched x))
noncomputable def foundPath_computes : PolyComputes foundPath :=
  (sink_computes.pair searched_computes).comp Lookup.run_computes

@[simp] theorem foundPath_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) :
    foundPath (input c b a z) = pathCode (ResidualSearch.search (fun u v => b u v < c u v) a n z) := by
  simp only [foundPath, sink_input, searched, searchInput, capacity_input, flow_input, source_input]
  change Lookup.run (pairBits (vertexCode z,
    BinaryResidualTable.paths (BinaryResidualIteration.run (BinaryResidualIteration.input c b a)))) = _
  rw [BinaryResidualIteration.run_input, BinaryResidualTable.paths_pack]
  simp only [tableCode, vertexCode, lookup_ofFn]

-- Update context: pair(old-flow-matrix, encoded vertex path).
def updateInput (b : Fin n → Fin n → ℚ) (p : List (Fin n)) : Word :=
  pairBits (RationalMatrix.encode b, WordList.encode (p.map vertexCode))
def context : Word → Word := extractPrefix ∘ extractPrefix
def row : Word → Word := discardPrefix ∘ extractPrefix
def col : Word → Word := discardPrefix
noncomputable def context_computes : PolyComputes context := extractPrefix_computes.comp extractPrefix_computes
noncomputable def row_computes : PolyComputes row := extractPrefix_computes.comp discardPrefix_computes
noncomputable def col_computes : PolyComputes col := discardPrefix_computes

noncomputable def oldEntry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (extractPrefix (context x), row x), col x))
noncomputable def oldEntry_computes : PolyComputes oldEntry :=
  (((context_computes.comp extractPrefix_computes).pair row_computes).pair col_computes).comp
    RationalMatrix.getEntry_computes

def deltaInput (x : Word) : Word := pairBits (pairBits (row x, col x), discardPrefix (context x))
noncomputable def deltaInput_computes : PolyComputes deltaInput :=
  (row_computes.pair col_computes).pair (context_computes.comp discardPrefix_computes)
noncomputable def deltaEntry : Word → Word := BinaryPathFlow.run ∘ deltaInput
noncomputable def deltaEntry_computes : PolyComputes deltaEntry := deltaInput_computes.comp BinaryPathFlow.run_computes
noncomputable def entryWords (x : Word) : Word := BinaryRational.addWords (pairBits (oldEntry x, deltaEntry x))
noncomputable def entryWords_computes : PolyComputes entryWords :=
  (oldEntry_computes.pair deltaEntry_computes).comp BinaryRational.addWords_computes

@[simp] theorem entryWords_input (b : Fin n → Fin n → ℚ) (p : List (Fin n)) (i j : Fin n) :
    entryWords (pairBits (pairBits (updateInput b p, vertexCode i), vertexCode j)) =
      BinaryRational.encode (b i j + (UnitFlow.pathFlow p i j : ℚ)) := by
  simp only [entryWords, oldEntry, deltaEntry, Function.comp_apply, deltaInput, context, row, col,
    extractPrefix_pairBits, discardPrefix_pairBits, updateInput, vertexCode]
  rw [RationalMatrix.getEntry_encode b i j]
  change BinaryRational.addWords (pairBits (BinaryRational.encode (b i j),
    BinaryPathFlow.run (BinaryPathFlow.input p i j))) = _
  rw [BinaryPathFlow.run_input, BinaryRational.addWords_pair]

noncomputable def rowInput (x : Word) : Word :=
  pairBits (x, Indices.run (extractPrefix (extractPrefix x)))
noncomputable def rowInput_computes : PolyComputes rowInput :=
  id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp Indices.run_computes)
noncomputable def rowWords : Word → Word := mapWith entryWords ∘ rowInput
noncomputable def rowWords_computes : PolyComputes rowWords :=
  rowInput_computes.comp (mapWith_computes entryWords_computes)

@[simp] theorem rowWords_input (b : Fin n → Fin n → ℚ) (p : List (Fin n)) (i : Fin n) :
    rowWords (pairBits (updateInput b p, vertexCode i)) =
      RationalMatrix.rowEncode (fun j => b i j + (UnitFlow.pathFlow p i j : ℚ)) := by
  have hi := indices_ofFn (fun i => RationalMatrix.rowEncode (b i))
  change Indices.run (RationalMatrix.encode b) = _ at hi
  simp only [rowWords, Function.comp_apply, rowInput, extractPrefix_pairBits, updateInput, hi,
    mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j => entryWords
    (pairBits (pairBits (updateInput b p, vertexCode i), vertexCode j)))) = _
  simp only [entryWords_input, RationalMatrix.rowEncode_eq]

noncomputable def updatePrep (x : Word) : Word := pairBits (x, Indices.run (extractPrefix x))
noncomputable def updatePrep_computes : PolyComputes updatePrep :=
  id_computes.pair (extractPrefix_computes.comp Indices.run_computes)
noncomputable def updatedFlow : Word → Word := mapWith rowWords ∘ updatePrep
noncomputable def updatedFlow_computes : PolyComputes updatedFlow :=
  updatePrep_computes.comp (mapWith_computes rowWords_computes)

@[simp] theorem updatedFlow_input (b : Fin n → Fin n → ℚ) (p : List (Fin n)) :
    updatedFlow (updateInput b p) =
      RationalMatrix.encode (fun i j => b i j + (UnitFlow.pathFlow p i j : ℚ)) := by
  have hi := indices_ofFn (fun i => RationalMatrix.rowEncode (b i))
  change Indices.run (RationalMatrix.encode b) = _ at hi
  simp only [updatedFlow, Function.comp_apply, updatePrep, updateInput, extractPrefix_pairBits, hi,
    mapWith_ofFn]
  change WordList.encode (List.ofFn (fun i => rowWords (pairBits (updateInput b p, vertexCode i)))) = _
  simp only [rowWords_input, RationalMatrix.encode]

noncomputable def run (x : Word) : Word :=
  if foundPath x = [] then flow x else updatedFlow (pairBits (flow x, (foundPath x).tail))
noncomputable def run_computes : PolyComputes run := by
  have hsome := (flow_computes.pair (foundPath_computes.comp WordOperations.tail_computes)).comp updatedFlow_computes
  have h := (foundPath_computes.comp isEmpty_computes).cond flow_computes hsome
  unfold run
  simpa only [Function.comp_def, decide_eq_true_eq] using h

def augmented (c b : Fin n → Fin n → ℚ) (a z : Fin n) : Fin n → Fin n → ℚ :=
  match ResidualSearch.search (fun u v => b u v < c u v) a n z with
  | none => b
  | some p => fun i j => b i j + (UnitFlow.pathFlow p i j : ℚ)

theorem run_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) :
    run (input c b a z) = RationalMatrix.encode (augmented c b a z) := by
  simp only [run, foundPath_input, flow_input, augmented]
  cases hp : ResidualSearch.search (fun u v => b u v < c u v) a n z with
  | none => simp [pathCode, Find.optionEncode]
  | some p =>
      simp only [pathCode, Option.map_some, Find.optionEncode, List.cons_ne_nil, ite_false,
        List.tail_cons]
      exact updatedFlow_input b p

theorem residual_cast (c : Fin n → Fin n → ℕ) (b : UnitFlow.Matrix (Fin n)) :
    (fun u v => (b u v : ℚ) < (c u v : ℚ)) = UnitMincut.residual c b := by
  funext u v
  apply propext
  change (b u v : ℚ) < (c u v : ℚ) ↔ b u v < (c u v : ℤ)
  norm_cast

theorem augmented_cast (c : Fin n → Fin n → ℕ) (b : UnitFlow.Matrix (Fin n)) (a z : Fin n) :
    augmented (fun i j => (c i j : ℚ)) (fun i j => (b i j : ℚ)) a z =
      fun i j => (UnitMincut.augment c a z b i j : ℚ) := by
  simp only [augmented, residual_cast, UnitMincut.augment]
  cases ResidualSearch.search (UnitMincut.residual c b) a n z with
  | none => rfl
  | some p => simp only [Int.cast_add]

theorem run_integerInput (c : Fin n → Fin n → ℕ) (b : UnitFlow.Matrix (Fin n)) (a z : Fin n) :
    run (input (fun i j => (c i j : ℚ)) (fun i j => (b i j : ℚ)) a z) =
      RationalMatrix.encode (fun i j => (UnitMincut.augment c a z b i j : ℚ)) := by
  rw [run_input, augmented_cast]

noncomputable def advance (x : Word) : Word :=
  pairBits (source x, pairBits (sink x, pairBits (capacity x, run x)))
noncomputable def advance_computes : PolyComputes advance :=
  source_computes.pair (sink_computes.pair (capacity_computes.pair run_computes))

theorem advance_input (c b : Fin n → Fin n → ℚ) (a z : Fin n) :
    advance (input c b a z) = input c (augmented c b a z) a z := by
  unfold advance
  rw [source_input, sink_input, capacity_input, run_input]
  rfl

end UnifiedPSD.BinaryFlowAugment
