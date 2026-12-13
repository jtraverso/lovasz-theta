import BinaryOddMachine
import BinaryRationalCapacity

/-! # The complete exact rational odd-cut separator in binary time -/

namespace UnifiedPSD.BinaryRationalOddSeparator

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryGraphMask (maskCode)

abbrev Word := List Bool
attribute [local irreducible] BinaryOddMachine.run BinaryRationalCapacity.run BinaryCutCapacity.run

variable {n : ℕ}

def input (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) (threshold : ℚ) : Word :=
  pairBits (RationalMatrix.encode c, pairBits (maskCode U, BinaryRational.encode threshold))
def matrix : Word → Word := extractPrefix
def terminals : Word → Word := extractPrefix ∘ discardPrefix
def threshold : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def matrix_computes : PolyComputes matrix := extractPrefix_computes
noncomputable def terminals_computes : PolyComputes terminals := discardPrefix_computes.comp extractPrefix_computes
noncomputable def threshold_computes : PolyComputes threshold := discardPrefix_computes.comp discardPrefix_computes

noncomputable def cut (x : Word) : Word := BinaryOddMachine.run
  (pairBits (BinaryRationalCapacity.run (matrix x), terminals x))
noncomputable def cut_computes : PolyComputes cut :=
  ((matrix_computes.comp BinaryRationalCapacity.run_computes).pair terminals_computes).comp BinaryOddMachine.run_computes

theorem cut_input (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) (t : ℚ)
    (he : Even U.card) (hU : 2 ≤ U.card) :
    cut (input c U t) = maskCode (RationalOddSeparation.minimumOddCut c U) := by
  simp only [cut, matrix, terminals, Function.comp_apply, input, extractPrefix_pairBits,
    discardPrefix_pairBits, BinaryRationalCapacity.run_input]
  exact BinaryOddMachine.run_input _ U he hU

noncomputable def value (x : Word) : Word := BinaryCutCapacity.run (pairBits (cut x, matrix x))
noncomputable def value_computes : PolyComputes value := (cut_computes.pair matrix_computes).comp BinaryCutCapacity.run_computes
noncomputable def good (x : Word) : Bool := decide
  (BinaryRational.decode (threshold x) ≤ BinaryRational.decode (value x))
noncomputable def good_computes : PolyComputes (fun x => [good x]) := by
  have h := ((RatOps.ofWords threshold_computes).pair (RatOps.ofWords value_computes)).comp BinaryRational.leWords_computes
  simpa only [good, Function.comp_def, BinaryRational.leWords_pair] using h
noncomputable def run (x : Word) : Word := if good x then [] else true :: cut x
noncomputable def run_computes : PolyComputes run :=
  good_computes.cond (const_computes []) (cut_computes.comp (prefix_computes true))

theorem run_input (c : Fin n → Fin n → ℚ) (U : Finset (Fin n)) (t : ℚ)
    (he : Even U.card) (hU : 2 ≤ U.card) :
    run (input c U t) = WordList.Find.optionEncode
      ((RationalOddSeparation.separate c U t).map maskCode) := by
  unfold run good value
  rw [cut_input c U t he hU]
  have hv := BinaryCutCapacity.run_pack c (RationalOddSeparation.minimumOddCut c U)
  change BinaryCutCapacity.run (pairBits (maskCode (RationalOddSeparation.minimumOddCut c U),
    RationalMatrix.encode c)) = BinaryRational.encode
      (RationalOddSeparation.cutValue c (RationalOddSeparation.minimumOddCut c U)) at hv
  simp only [matrix, threshold, Function.comp_apply, input, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [hv]
  simp only [BinaryRational.decode_encode, decide_eq_true_eq, RationalOddSeparation.separate]
  by_cases h : t ≤ RationalOddSeparation.cutValue c (RationalOddSeparation.minimumOddCut c U)
  · simp only [h, ite_true, not_lt_of_ge h, ite_false, Option.map_none, WordList.Find.optionEncode]
  · simp only [h, ite_false, lt_of_not_ge h, ite_true, Option.map_some, WordList.Find.optionEncode]

end UnifiedPSD.BinaryRationalOddSeparator
