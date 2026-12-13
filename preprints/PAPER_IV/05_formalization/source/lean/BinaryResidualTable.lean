import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode
import MaterializedResidualSearch

/-! # Binary-machine assembly of a complete residual-search table update

The machine reads encoded capacity/flow matrices, looks up stored paths,
selects the first available predecessor and materializes all new paths.
Its semantic equality is the actual `ResidualSearch.step` on arbitrary tables.
-/

namespace UnifiedPSD.BinaryResidualTable

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run RationalMatrix.getEntry

variable {n : ℕ}

abbrev Word := List Bool

def vertexCode (v : Fin n) : Word := v.val.bits

def pathCode (p : Option (List (Fin n))) : Word :=
  Find.optionEncode (p.map (fun l => WordList.encode (l.map vertexCode)))

def tableCode (p : ResidualSearch.Table n) : Word :=
  WordList.encode (List.ofFn (fun v => pathCode (p v)))

def pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) : Word :=
  pairBits (RationalMatrix.encode c, pairBits (RationalMatrix.encode b, tableCode p))

def capacity : Word → Word := extractPrefix

def flow : Word → Word := extractPrefix ∘ discardPrefix

def paths : Word → Word := discardPrefix ∘ discardPrefix

noncomputable def capacity_computes : PolyComputes capacity := extractPrefix_computes
noncomputable def flow_computes : PolyComputes flow := discardPrefix_computes.comp extractPrefix_computes
noncomputable def paths_computes : PolyComputes paths := discardPrefix_computes.comp discardPrefix_computes

@[simp] theorem capacity_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) :
    capacity (pack c b p) = RationalMatrix.encode c := by simp [capacity, pack]
@[simp] theorem flow_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) :
    flow (pack c b p) = RationalMatrix.encode b := by simp [flow, pack]
@[simp] theorem paths_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) :
    paths (pack c b p) = tableCode p := by simp [paths, pack]

-- Vertex context: pair(state, destination); predicate context: pair(vertex context, source).
def state : Word → Word := extractPrefix

def vertex : Word → Word := discardPrefix

noncomputable def state_computes : PolyComputes state := extractPrefix_computes
noncomputable def vertex_computes : PolyComputes vertex := discardPrefix_computes

noncomputable def currentPath (x : Word) : Word :=
  Lookup.run (pairBits (vertex x, paths (state x)))
noncomputable def currentPath_computes : PolyComputes currentPath :=
  (vertex_computes.pair (state_computes.comp paths_computes)).comp Lookup.run_computes

@[simp] theorem currentPath_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) (v : Fin n) :
    currentPath (pairBits (pack c b p, vertexCode v)) = pathCode (p v) := by
  simp only [currentPath, vertex, state, extractPrefix_pairBits, discardPrefix_pairBits,
    paths_pack, tableCode, vertexCode, lookup_ofFn]

def context : Word → Word := extractPrefix

def source : Word → Word := discardPrefix

noncomputable def context_computes : PolyComputes context := extractPrefix_computes
noncomputable def source_computes : PolyComputes source := discardPrefix_computes

noncomputable def capacityEntry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (capacity (state (context x)), source x), vertex (context x)))
noncomputable def flowEntry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (flow (state (context x)), source x), vertex (context x)))
noncomputable def sourcePath (x : Word) : Word :=
  Lookup.run (pairBits (source x, paths (state (context x))))
noncomputable def capacityEntry_computes : PolyComputes capacityEntry :=
  PolyComputes.comp (f := fun x => pairBits
    (pairBits (capacity (state (context x)), source x), vertex (context x)))
    (g := RationalMatrix.getEntry)
    ((((context_computes.comp state_computes).comp capacity_computes).pair source_computes).pair
      (context_computes.comp vertex_computes)) RationalMatrix.getEntry_computes
noncomputable def flowEntry_computes : PolyComputes flowEntry :=
  PolyComputes.comp (f := fun x => pairBits
    (pairBits (flow (state (context x)), source x), vertex (context x)))
    (g := RationalMatrix.getEntry)
    ((((context_computes.comp state_computes).comp flow_computes).pair source_computes).pair
      (context_computes.comp vertex_computes)) RationalMatrix.getEntry_computes
noncomputable def sourcePath_computes : PolyComputes sourcePath :=
  (source_computes.pair ((context_computes.comp state_computes).comp paths_computes)).comp
    Lookup.run_computes

noncomputable def nonResidual (x : Word) : Bool :=
  decide (BinaryRational.decode (capacityEntry x) ≤ BinaryRational.decode (flowEntry x))
noncomputable def nonResidual_computes : PolyComputes (fun x => [nonResidual x]) := by
  have h := ((RatOps.ofWords capacityEntry_computes).pair (RatOps.ofWords flowEntry_computes)).comp
    BinaryRational.leWords_computes
  simpa only [nonResidual, Function.comp_def, BinaryRational.leWords_pair] using h

noncomputable def predicate (x : Word) : Bool :=
  if sourcePath x = [] then false else !nonResidual x
noncomputable def predicate_computes : PolyComputes (fun x => [predicate x]) := by
  have hnot := nonResidual_computes.cond (const_computes [false]) (const_computes [true])
  have h := (sourcePath_computes.comp isEmpty_computes).cond (const_computes [false]) hnot
  convert h using 1
  funext x
  simp only [predicate, decide_eq_true_eq]
  by_cases hs : sourcePath x = []
  · simp only [hs, ite_true]
  · cases nonResidual x <;> simp only [hs, ite_false, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, ite_true]

@[simp] theorem predicate_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n)
    (v u : Fin n) :
    predicate (pairBits (pairBits (pack c b p, vertexCode v), vertexCode u)) =
      (decide (b u v < c u v) && (p u).isSome) := by
  simp only [predicate, sourcePath, nonResidual, capacityEntry, flowEntry, source, context,
    state, vertex, extractPrefix_pairBits, discardPrefix_pairBits, capacity_pack, flow_pack,
    paths_pack, tableCode, vertexCode, lookup_ofFn]
  rw [RationalMatrix.getEntry_encode c u v, RationalMatrix.getEntry_encode b u v]
  simp only [BinaryRational.decode_encode]
  cases p u <;> simp [pathCode, Find.optionEncode, ← decide_not, not_le]

noncomputable def found (x : Word) : Word :=
  Find.run predicate (pairBits (x, Indices.run (paths (state x))))
noncomputable def found_computes : PolyComputes found :=
  (id_computes.pair ((state_computes.comp paths_computes).comp Indices.run_computes)).comp
    (Find.run_computes predicate_computes)

@[simp] theorem found_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) (v : Fin n) :
    found (pairBits (pack c b p, vertexCode v)) = Find.optionEncode
      ((ResidualSearch.predecessor (fun u v => b u v < c u v) p v).map vertexCode) := by
  simp only [found, state, extractPrefix_pairBits, paths_pack, tableCode, indices_ofFn,
    Find.run_encode]
  rw [List.ofFn_eq_map, List.find?_map]
  have hpred : (fun u : Fin n => predicate
      (pairBits (pairBits (pack c b p, vertexCode v), u.val.bits))) =
      (fun u : Fin n => decide (b u v < c u v) && (p u).isSome) := by
    funext u
    exact predicate_pack c b p v u
  simp only [Function.comp_def]
  rw [hpred]
  rfl

noncomputable def selectedPath (x : Word) : Word :=
  Lookup.run (pairBits ((found x).tail, paths (state x)))
noncomputable def selectedPath_computes : PolyComputes selectedPath :=
  ((found_computes.comp WordOperations.tail_computes).pair
    (state_computes.comp paths_computes)).comp Lookup.run_computes
noncomputable def newPath (x : Word) : Word :=
  if found x = [] then [] else true :: WordList.cons (vertex x) (selectedPath x).tail
noncomputable def newPath_computes : PolyComputes newPath := by
  have hsome := (WordList.cons_computes vertex_computes
    (selectedPath_computes.comp WordOperations.tail_computes)).comp (prefix_computes true)
  have h := (found_computes.comp isEmpty_computes).cond (const_computes []) hsome
  unfold newPath
  simpa only [Function.comp_def, decide_eq_true_eq] using h

noncomputable def nextVertex (x : Word) : Word :=
  if currentPath x = [] then newPath x else currentPath x
noncomputable def nextVertex_computes : PolyComputes nextVertex := by
  have h := (currentPath_computes.comp isEmpty_computes).cond newPath_computes currentPath_computes
  unfold nextVertex
  simpa only [Function.comp_def, decide_eq_true_eq] using h

theorem selectedPath_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n)
    (v u : Fin n)
    (hu : ResidualSearch.predecessor (fun u v => b u v < c u v) p v = some u) :
    selectedPath (pairBits (pack c b p, vertexCode v)) = pathCode (p u) := by
  unfold selectedPath
  rw [found_pack, hu]
  simp only [Option.map_some, Find.optionEncode, List.tail_cons, state,
    extractPrefix_pairBits, paths_pack, tableCode, vertexCode, lookup_ofFn]

@[simp] theorem nextVertex_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) (v : Fin n) :
    nextVertex (pairBits (pack c b p, vertexCode v)) =
      pathCode (ResidualSearch.step (fun u v => b u v < c u v) p v) := by
  rw [nextVertex, currentPath_pack]
  cases hp : p v with
  | some l => simp [hp, pathCode, Find.optionEncode, ResidualSearch.step]
  | none =>
      simp only [pathCode, Option.map_none, Find.optionEncode, ite_true]
      rw [newPath, found_pack]
      cases hu : ResidualSearch.predecessor (fun u v => b u v < c u v) p v with
      | none => simp [ResidualSearch.step, hp, hu, Find.optionEncode]
      | some u =>
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
            (ResidualSearch.predecessor_some (fun u v => b u v < c u v) p v u hu).2
          rw [selectedPath_pack c b p v u hu]
          simp [ResidualSearch.step, hp, hu, hl, pathCode, Find.optionEncode,
            vertex, WordList.encode]

noncomputable def updatedPaths (x : Word) : Word :=
  mapWith nextVertex (pairBits (x, Indices.run (paths x)))
noncomputable def updatedPaths_computes : PolyComputes updatedPaths :=
  PolyComputes.comp (f := fun x => pairBits (x, Indices.run (paths x)))
    (g := mapWith nextVertex)
    (id_computes.pair (paths_computes.comp Indices.run_computes))
    (mapWith_computes nextVertex_computes)

@[simp] theorem updatedPaths_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) :
    updatedPaths (pack c b p) = tableCode (ResidualSearch.step (fun u v => b u v < c u v) p) := by
  simp only [updatedPaths, paths_pack, tableCode, indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v => nextVertex (pairBits (pack c b p, vertexCode v)))) = _
  simp only [nextVertex_pack]

noncomputable def run (x : Word) : Word := pairBits (capacity x, pairBits (flow x, updatedPaths x))
noncomputable def run_computes : PolyComputes run :=
  capacity_computes.pair (flow_computes.pair updatedPaths_computes)

@[simp] theorem run_pack (c b : Fin n → Fin n → ℚ) (p : ResidualSearch.Table n) :
    run (pack c b p) = pack c b (ResidualSearch.step (fun u v => b u v < c u v) p) := by
  unfold run
  rw [capacity_pack, flow_pack, updatedPaths_pack]
  rfl

end UnifiedPSD.BinaryResidualTable
