import BinaryMatchingRows
import BinaryWordLists

/-! # The concrete polynomial basic-row list and first-violation scan -/

namespace UnifiedPSD.BinaryMatchingBasicRows

open OAI.BinaryMatching RationalMatchingCoordinates RationalMatchingSeparation
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool
attribute [local irreducible] BinaryMatchingRows.run BinaryWordLists.flatMapWith BinaryRow.run
  BinaryPairCoordinates.run BinaryEllipsoidInitial.indices

variable {n : ℕ}

def rowCode (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) : Word :=
  BinaryRow.encode (MatchingSeparationRows.row ε w K r)

def labeled (k : ℕ) (x : Word) : Word := pairBits (extractPrefix x, pairBits (k.bits, discardPrefix x))
noncomputable def labeled_computes (k : ℕ) : PolyComputes (labeled k) :=
  extractPrefix_computes.pair ((const_computes k.bits).pair discardPrefix_computes)
noncomputable def make (k : ℕ) : Word → Word := BinaryMatchingRows.run ∘ labeled k
noncomputable def make_computes (k : ℕ) : PolyComputes (make k) :=
  (labeled_computes k).comp BinaryMatchingRows.run_computes
noncomputable def pairRows (k l : ℕ) (x : Word) : Word := cons (make k x) (cons (make l x) [])
noncomputable def pairRows_computes (k l : ℕ) : PolyComputes (pairRows k l) :=
  cons_computes (make_computes k) (cons_computes (make_computes l) (const_computes []))

attribute [local irreducible] pairRows

theorem edgeRows_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (e : Pair n) :
    pairRows 0 1 (pairBits (BinaryMatchingContext.code ε w K, BinaryPairCoordinates.code e)) =
      encode ([Constraint.lower e, Constraint.upper e].map (rowCode ε w K)) := by
  unfold pairRows make labeled
  simp only [Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits]
  change cons (BinaryMatchingRows.run (BinaryMatchingRows.input ε w K (.lower e)))
    (cons (BinaryMatchingRows.run (BinaryMatchingRows.input ε w K (.upper e))) []) = _
  rw [BinaryMatchingRows.run_input, BinaryMatchingRows.run_input]
  rfl

theorem vertexRows_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin n) :
    pairRows 2 3 (pairBits (BinaryMatchingContext.code ε w K, v.val.bits)) =
      encode ([Constraint.degreeLower v, Constraint.degreeUpper v].map (rowCode ε w K)) := by
  unfold pairRows make labeled
  simp only [Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits]
  change cons (BinaryMatchingRows.run (BinaryMatchingRows.input ε w K (.degreeLower v)))
    (cons (BinaryMatchingRows.run (BinaryMatchingRows.input ε w K (.degreeUpper v))) []) = _
  rw [BinaryMatchingRows.run_input, BinaryMatchingRows.run_input]
  rfl

noncomputable def edges (x : Word) : Word := BinaryWordLists.flatMapWith (pairRows 0 1)
  (pairBits (x, BinaryPairCoordinates.run (BinaryMatchingContext.order x)))
noncomputable def edges_computes : PolyComputes edges :=
  (id_computes.pair (BinaryMatchingContext.order_computes.comp BinaryPairCoordinates.run_computes)).comp
    (BinaryWordLists.flatMapWith_computes (pairRows_computes 0 1))
noncomputable def vertices (x : Word) : Word := BinaryWordLists.flatMapWith (pairRows 2 3)
  (pairBits (x, BinaryEllipsoidInitial.indices (BinaryMatchingContext.order x)))
noncomputable def vertices_computes : PolyComputes vertices :=
  (id_computes.pair (BinaryMatchingContext.order_computes.comp BinaryEllipsoidInitial.indices_computes)).comp
    (BinaryWordLists.flatMapWith_computes (pairRows_computes 2 3))
noncomputable def objective (x : Word) : Word := cons (BinaryMatchingRows.run
  (pairBits (x, pairBits ((4 : ℕ).bits, [])))) []
noncomputable def objective_computes : PolyComputes objective :=
  cons_computes ((id_computes.pair ((const_computes (4 : ℕ).bits).pair (const_computes []))).comp
    BinaryMatchingRows.run_computes) (const_computes [])
noncomputable def all (x : Word) : Word := edges x ++ vertices x ++ objective x
noncomputable def all_computes : PolyComputes all := (edges_computes.append vertices_computes).append objective_computes

theorem edges_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    edges (BinaryMatchingContext.code ε w K) = encode
      (((edgeList n).flatMap (fun e => [Constraint.lower e,Constraint.upper e])).map (rowCode ε w K)) := by
  rw [edges, BinaryMatchingContext.order_code, BinaryPairCoordinates.run_input,
    BinaryPairCoordinates.coordinateList_eq_edgeList]
  exact BinaryWordLists.flatMapWith_map (pairRows 0 1) _ _ BinaryPairCoordinates.code (rowCode ε w K)
    (fun e => [.lower e,.upper e]) (fun e _ => edgeRows_input ε w K e)

theorem vertices_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    vertices (BinaryMatchingContext.code ε w K) = encode
      (((List.finRange n).flatMap (fun v => [Constraint.degreeLower v,Constraint.degreeUpper v])).map (rowCode ε w K)) := by
  rw [vertices, BinaryMatchingContext.order_code, BinaryEllipsoidInitial.indices_replicate, List.ofFn_eq_map]
  exact BinaryWordLists.flatMapWith_map (pairRows 2 3) (BinaryMatchingContext.code ε w K)
    (List.finRange n) (fun v : Fin n => v.val.bits) (rowCode ε w K)
    (fun v => [.degreeLower v,.degreeUpper v]) (fun v _ => vertexRows_input ε w K v)

theorem objective_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    objective (BinaryMatchingContext.code ε w K) = encode ([Constraint.objective].map (rowCode ε w K)) := by
  change cons (BinaryMatchingRows.run (BinaryMatchingRows.input ε w K .objective)) [] = _
  rw [BinaryMatchingRows.run_input]
  rfl

theorem all_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    all (BinaryMatchingContext.code ε w K) =
      BinaryRow.rowsEncode ((basicList n).map (MatchingSeparationRows.row ε w K)) := by
  rw [all, edges_input, vertices_input, objective_input]
  simp only [BinaryRow.rowsEncode, basicList, List.map_append, List.map_map, Function.comp_def,
    BinaryWordLists.encode_append]
  rfl

def input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) : Word :=
  pairBits (BinaryMatchingContext.code ε w K, RationalMatrix.rowEncode v)
noncomputable def run (x : Word) : Word := BinaryRow.run
  (pairBits (discardPrefix x, all (extractPrefix x)))
noncomputable def run_computes : PolyComputes run :=
  (discardPrefix_computes.pair (extractPrefix_computes.comp all_computes)).comp BinaryRow.run_computes

theorem badRow_eq (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) :
    Ellipsoid.badRow ((basicList n).map (MatchingSeparationRows.row ε w K)) v =
      (badBasic ε w K (decode v)).map (MatchingSeparationRows.row ε w K) := by
  rw [Ellipsoid.badRow, List.find?_map]
  have hp : ∀ r : Constraint n,
      decide ((MatchingSeparationRows.row ε w K r).bound < (MatchingSeparationRows.row ε w K r).value v) =
        decide (¬ Holds ε w K (decode v) r) := by
    intro r
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← MatchingSeparationRows.row_holds]
    change (MatchingSeparationRows.row ε w K r).bound < (MatchingSeparationRows.row ε w K r).value v ↔
      ¬ (MatchingSeparationRows.row ε w K r).value v ≤ (MatchingSeparationRows.row ε w K r).bound
    exact not_le.symm
  simp only [Function.comp_def, hp, badBasic]

theorem run_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) :
    run (input ε w K v) = Find.optionEncode
      ((badBasic ε w K (decode v)).map (rowCode ε w K)) := by
  simp only [run, input, extractPrefix_pairBits, discardPrefix_pairBits, all_input]
  rw [BinaryRow.run_pack, badRow_eq, Option.map_map]
  rfl

end UnifiedPSD.BinaryMatchingBasicRows
