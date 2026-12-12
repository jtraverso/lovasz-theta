import BookPairMachineCorrectness
import BookPairPositions
import RationalMaximizingPair

/-! # One binary machine computes a globally optimal coordinate pair

The output record identifies its input positions by suffix lengths. All five
squared coordinates and the value are realized by one global maximum of the
arbitrary rational diagonal-coupled two-sphere objective.
-/

namespace UnifiedPSD.BookPairGlobalMachine

open BeyondBethe Complexity RationalExpressionMachine RationalOracleMachine
  PairRationalOracle BookPairBinaryMachine BookPairSelectionCorrectness
  BookPairMachineCorrectness BookPairPositions RationalMaximizingPair
  RationalDiagonalMaximum FiniteCoordinatePairs

abbrev firstWeights (qs : List BookPairBinaryMachine.Coeff) : Fin qs.length → ℚ :=
  fun i => (qs.get i).1

abbrev secondWeights (qs : List BookPairBinaryMachine.Coeff) : Fin qs.length → ℚ :=
  fun i => (qs.get i).2

/-- The optimizer is obtained from the actual machine output. No optimal
pair, selected indices, or geometric solution is provided as an input. -/
theorem bookProgram_realized (c : ℚ) (qs : List BookPairBinaryMachine.Coeff)
    (hqs : 2 ≤ qs.length) :
    ∃ p : Record, ∃ i j : Fin qs.length,
    ∃ w : RationalMaximum (firstWeights qs) (secondWeights qs) c,
      bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
        recordCode p.first p.second p.data ∧
      i < j ∧ i.val = qs.length - p.first.length ∧
      j.val = qs.length - p.second.length ∧
      w.uSquares = rationalPairLift i j p.data.u₁sq p.data.u₂sq ∧
      w.vSquares = rationalPairLift i j p.data.v₁sq p.data.v₂sq ∧
      w.couplingSquare = p.data.dotsq ∧ w.value = p.data.value := by
  obtain ⟨p, hcode, hmem, hmax⟩ := bookProgram_attains c qs hqs
  obtain ⟨i, j, hij, hi, hj, hdata⟩ := mem_candidates_positions c qs p hmem
  have hdom : ∀ k l : Fin qs.length, k < l →
      (pairOracle (firstWeights qs k) (firstWeights qs l)
        (secondWeights qs k) (secondWeights qs l) c).value ≤
      (pairOracle (firstWeights qs i) (firstWeights qs j)
        (secondWeights qs i) (secondWeights qs j) c).value := by
    intro k l hkl
    obtain ⟨q, hq, hqdata⟩ := pair_present c qs k l hkl
    simpa only [hqdata, hdata] using hmax q hq
  obtain ⟨w, hU, hV, hD, hW⟩ := pair_realized_of_dominating
    (firstWeights qs) (secondWeights qs) c hqs i j hij hdom
  refine ⟨p, i, j, w, hcode, hij, hi, hj, ?_, ?_, ?_, ?_⟩
  · simpa only [hdata] using hU
  · simpa only [hdata] using hV
  · simpa only [hdata] using hD
  · simpa only [hdata] using hW

/-- The same function has a standard binary Turing-machine polynomial-time
bound and returns the actual rational squared coordinates of a global
optimizer. Input order and all zero/sign degeneracies are preserved. -/
theorem bookProgram_polytime_realized :
    bookProgram ∈ FP ∧
    ∀ (c : ℚ) (qs : List BookPairBinaryMachine.Coeff), 2 ≤ qs.length →
      ∃ p : Record, ∃ i j : Fin qs.length,
      ∃ w : RationalMaximum (firstWeights qs) (secondWeights qs) c,
        bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
          recordCode p.first p.second p.data ∧
        i < j ∧ i.val = qs.length - p.first.length ∧
        j.val = qs.length - p.second.length ∧
        w.uSquares = rationalPairLift i j p.data.u₁sq p.data.u₂sq ∧
        w.vSquares = rationalPairLift i j p.data.v₁sq p.data.v₂sq ∧
        w.couplingSquare = p.data.dotsq ∧ w.value = p.data.value :=
  ⟨bookProgram_mem_FP, bookProgram_realized⟩

end UnifiedPSD.BookPairGlobalMachine
