import MatchingStateReduction
import CommonDenominatorBounds

/-! # Exact rational transport and denominator closure for matching values -/

namespace UnifiedPSD.RationalMatchingValues

open GraphPairCapacity MatchingStateReduction CommonDenominatorBounds

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem cast_matchingValue (w : G.edgeSet → ℚ) (M : MatchingState G) :
    ((matchingValue G w M : ℚ) : ℝ) = matchingValue G (fun e => (w e : ℝ)) M := by
  simp [matchingValue]

theorem cast_matchingOptimum (w : G.edgeSet → ℚ) (S : Finset V) :
    ((matchingOptimum G w S : ℚ) : ℝ) = matchingOptimum G (fun e => (w e : ℝ)) S := by
  obtain ⟨M,hM,hval⟩ := matchingOptimum_attained G w S
  rw [hval,cast_matchingValue]
  apply le_antisymm (matchingValue_le_optimum G _ S M hM)
  obtain ⟨N,hN,hNval⟩ := matchingOptimum_attained G (fun e => (w e : ℝ)) S
  rw [hNval,← cast_matchingValue,← cast_matchingValue]
  have hh := matchingValue_le_optimum G w S N hN
  rw [hval] at hh
  exact_mod_cast hh

omit [Fintype V] [DecidableRel G.Adj] in
theorem matchingValue_scaled (D : ℕ) (w : G.edgeSet → ℚ)
    (hw : ∀ e,ScaledIntegral D (w e)) (M : MatchingState G) :
    ScaledIntegral D (matchingValue G w M) :=
  scaledIntegral_sum M.val D w (fun e _ => hw e)

theorem matchingOptimum_scaled (D : ℕ) (w : G.edgeSet → ℚ)
    (hw : ∀ e,ScaledIntegral D (w e)) (S : Finset V) :
    ScaledIntegral D (matchingOptimum G w S) := by
  obtain ⟨M,_,he⟩ := matchingOptimum_attained G w S
  rw [he]
  exact matchingValue_scaled G D w hw M

end

end UnifiedPSD.RationalMatchingValues
