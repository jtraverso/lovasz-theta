import BinaryOptionalLift
import BinaryMatchingSeparator

/-! # Exact optional matching decision by one polynomial binary machine

This assembly fixes the separator to the verified rational odd-cut machine.
The exported function has no oracle argument and satisfies the shared
threshold contract used by value bisection and matching recovery.
-/

namespace UnifiedPSD.BinaryConcreteMatchingDecision

open scoped BigOperators

open OAI.BinaryMatching RationalMatchingCoordinates
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool
variable {n : ℕ}

theorem represents (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (he : Even n) (hn : 2≤n) :
    BinaryOracleEllipsoidStep.Represents BinaryMatchingSeparator.run
      (BinaryMatchingContext.code ε w K) (MatchingOracleEllipsoid.constraints ε w K he hn) := by
  intro v
  exact BinaryMatchingSeparator.run_input ε w K v he hn

noncomputable def perfect : Word → Word := BinaryPerfectParameters.run BinaryMatchingSeparator.run
noncomputable def perfect_computes : PolyComputes perfect :=
  BinaryPerfectParameters.run_computes BinaryMatchingSeparator.run_computes

theorem perfect_input (w : Pair n → ℤ) (K : ℤ) (he : Even n) (hn : 4≤n) :
    perfect (BinaryPerfectParameters.input w K) =
      [WeightedPerfectDecision.decideThreshold w K he hn] :=
  BinaryPerfectParameters.run_input BinaryMatchingSeparator.run w K he hn
    (represents _ w K he (by omega))

noncomputable def run : Word → Word := BinaryOptionalLift.run BinaryMatchingSeparator.run
noncomputable def run_computes : PolyComputes run :=
  BinaryOptionalLift.run_computes BinaryMatchingSeparator.run_computes

theorem run_input (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ) :
    run (BinaryOptionalEncoding.thresholdInput A w k) =
      [OptionalMatchingValue.decideThreshold A w (k:ℤ)] := by
  apply BinaryOptionalLift.run_input
  intro he hn
  exact represents _ _ _ he (by omega)

theorem thresholdContract : BinaryOptionalEncoding.ThresholdContract run := by
  intro n A w k
  exact run_input A w k

theorem run_correct (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ) :
    run (BinaryOptionalEncoding.thresholdInput A w k) = [true] ↔
      ∃ M, M⊆A ∧ SortedMatchingDoubling.IsMatching M ∧ (k:ℤ)≤∑ e∈M,w e := by
  rw [run_input,List.singleton_inj]
  exact OptionalMatchingValue.decideThreshold_correct A w (k:ℤ)

end UnifiedPSD.BinaryConcreteMatchingDecision
