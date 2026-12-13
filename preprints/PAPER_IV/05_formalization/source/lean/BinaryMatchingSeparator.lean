import BinaryMatchingBasicRows
import BinaryPairMatrix
import BinaryRationalOddSeparator

/-! # The complete exact matching separation function in polynomial binary time

The function first scans the explicit polynomial basic-row list. Its odd-cut
fallback is the verified rational scaling, max-flow, terminal-cut and bounded
recursive odd-cut machine. The final theorem returns the literal existing
`MatchingSeparationRows.separate` result, with the same deterministic choices.
-/

namespace UnifiedPSD.BinaryMatchingSeparator

open OAI.BinaryMatching RationalMatchingCoordinates RationalMatchingSeparation
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryGraphMask (maskCode)

abbrev Word := List Bool
abbrev input := @BinaryMatchingBasicRows.input
attribute [local irreducible] BinaryMatchingBasicRows.run BinaryPairMatrix.run
  BinaryRationalOddSeparator.run BinaryMatchingRows.run WordList.mapWith
  BinaryEllipsoidInitial.indices

variable {n : ℕ}

def context : Word → Word := extractPrefix
noncomputable def context_computes : PolyComputes context := extractPrefix_computes
noncomputable def vertices : Word → Word := BinaryEllipsoidInitial.indices ∘ BinaryMatchingContext.order ∘ context
noncomputable def vertices_computes : PolyComputes vertices :=
  (context_computes.comp BinaryMatchingContext.order_computes).comp BinaryEllipsoidInitial.indices_computes
noncomputable def terminals (x : Word) : Word := mapWith (fun _ => [true]) (pairBits ([], vertices x))
noncomputable def terminals_computes : PolyComputes terminals :=
  ((const_computes []).pair vertices_computes).comp (mapWith_computes (const_computes [true]))
noncomputable def threshold (x : Word) : Word := BinaryRational.encode
  (1-BinaryRational.decode (BinaryMatchingContext.epsilon (context x)))
noncomputable def threshold_computes : PolyComputes threshold :=
  RatOps.sub (RatOps.const 1) (RatOps.ofWords (context_computes.comp BinaryMatchingContext.epsilon_computes))
noncomputable def oddMask (x : Word) : Word := BinaryRationalOddSeparator.run
  (pairBits (BinaryPairMatrix.run x, pairBits (terminals x, threshold x)))
noncomputable def oddMask_computes : PolyComputes oddMask :=
  (BinaryPairMatrix.run_computes.pair (terminals_computes.pair threshold_computes)).comp
    BinaryRationalOddSeparator.run_computes

theorem terminals_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) :
    terminals (input ε w K v) = maskCode (Finset.univ : Finset (Fin n)) := by
  simp only [terminals, vertices, Function.comp_apply, context, input, BinaryMatchingBasicRows.input,
    extractPrefix_pairBits, BinaryMatchingContext.order_code, BinaryEllipsoidInitial.indices_replicate,
    mapWith_ofFn, maskCode]
  simp

theorem threshold_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ) :
    threshold (input ε w K v) = BinaryRational.encode (1-ε) := by
  simp only [threshold, context, input, BinaryMatchingBasicRows.input, extractPrefix_pairBits,
    BinaryMatchingContext.epsilon_code, BinaryRational.decode_encode]

theorem oddMask_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ)
    (he : Even n) (hn : 2 ≤ n) :
    oddMask (input ε w K v) = Find.optionEncode
      ((PairMatrixBridge.oddSeparator (decode v) (1-ε)).map maskCode) := by
  unfold oddMask
  have hm := BinaryPairMatrix.run_input ε w K v
  change BinaryPairMatrix.run (input ε w K v) = _ at hm
  rw [hm, terminals_input, threshold_input]
  exact BinaryRationalOddSeparator.run_input _ Finset.univ (1-ε)
    (by simpa using he) (by simpa using hn)

noncomputable def oddRow (x : Word) : Word := BinaryMatchingRows.run
  (pairBits (context x, pairBits ((5 : ℕ).bits, (oddMask x).tail)))
noncomputable def oddRow_computes : PolyComputes oddRow :=
  (context_computes.pair ((const_computes (5 : ℕ).bits).pair (oddMask_computes.comp WordOperations.tail_computes))).comp
    BinaryMatchingRows.run_computes
noncomputable def oddResult (x : Word) : Word := if oddMask x = [] then [] else true :: oddRow x
noncomputable def oddResult_computes : PolyComputes oddResult := by
  have h := (oddMask_computes.comp isEmpty_computes).cond (const_computes [])
    (oddRow_computes.comp (prefix_computes true))
  unfold oddResult
  simpa only [Function.comp_def, decide_eq_true_eq] using h
noncomputable def run (x : Word) : Word :=
  if BinaryMatchingBasicRows.run x = [] then oddResult x else BinaryMatchingBasicRows.run x
noncomputable def run_computes : PolyComputes run := by
  have h := (BinaryMatchingBasicRows.run_computes.comp isEmpty_computes).cond
    oddResult_computes BinaryMatchingBasicRows.run_computes
  unfold run
  simpa only [Function.comp_def, decide_eq_true_eq] using h

theorem oddResult_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ)
    (he : Even n) (hn : 2 ≤ n) :
    oddResult (input ε w K v) = Find.optionEncode
      ((PairMatrixBridge.oddSeparator (decode v) (1-ε)).map
        (fun S => BinaryRow.encode (MatchingSeparationRows.row ε w K (.oddCut S)))) := by
  unfold oddResult
  rw [oddMask_input ε w K v he hn]
  cases h : PairMatrixBridge.oddSeparator (decode v) (1-ε) with
  | none => simp [Find.optionEncode]
  | some S =>
      simp only [Option.map_some, Find.optionEncode, List.cons_ne_nil, ite_false]
      unfold oddRow
      rw [oddMask_input ε w K v he hn, h]
      simp only [Option.map_some, Find.optionEncode, List.tail_cons, context, input,
        BinaryMatchingBasicRows.input, extractPrefix_pairBits]
      have hr := BinaryMatchingRows.run_input ε w K (.oddCut S)
      change BinaryMatchingRows.run (pairBits (BinaryMatchingContext.code ε w K,
        pairBits ((5 : ℕ).bits, maskCode S))) = _ at hr
      rw [hr]

theorem run_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (v : Fin (dimension n) → ℚ)
    (he : Even n) (hn : 2 ≤ n) :
    run (input ε w K v) = Find.optionEncode
      ((MatchingSeparationRows.separate ε w K v).map BinaryRow.encode) := by
  unfold run
  rw [BinaryMatchingBasicRows.run_input]
  cases hb : badBasic ε w K (decode v) with
  | none =>
      simp only [Option.map_none, Find.optionEncode, ite_true]
      rw [oddResult_input ε w K v he hn]
      simp only [MatchingSeparationRows.separate, RationalMatchingSeparation.separate, hb, Option.map_map]
      rfl
  | some r =>
      simp only [Option.map_some, Find.optionEncode, List.cons_ne_nil, ite_false,
        MatchingSeparationRows.separate, RationalMatchingSeparation.separate, hb,
        BinaryMatchingBasicRows.rowCode]

end UnifiedPSD.BinaryMatchingSeparator
