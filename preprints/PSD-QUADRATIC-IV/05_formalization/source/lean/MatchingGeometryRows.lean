import MatchingSeparationRows
import WeightedPerfectGeometry

/-! The executable separator's literal rows are exactly the real relaxed
matching system used by the integer-gap and interior-radius proofs. -/

open scoped BigOperators

namespace UnifiedPSD.MatchingGeometryRows

open OAI.BinaryMatching OAI.MatchingEntropy
open OAI.MetricKMedianRecovery.RationalLinearFeasibility
open RationalMatchingSeparation RationalMatchingCoordinates MatchingSeparationRows

variable {n : ℕ}

def LabelHolds (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℝ) : Constraint n → Prop
  | .lower e => 0 ≤ x e
  | .upper e => x e ≤ 1
  | .degreeLower v => 1 - (ε : ℝ) ≤ (completeGraph n).degree x v
  | .degreeUpper v => (completeGraph n).degree x v ≤ 1 + (ε : ℝ)
  | .objective => (K : ℝ) - 1/4 ≤ WeightedPerfectGeometry.score w x
  | .oddCut S => 1 - (ε : ℝ) ≤ (completeGraph n).cutMass x S

theorem row_realValue (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n)
    (v : Fin (dimension n) → ℝ) :
    (row ε w K r).realValue v = ∑ e, (coefficients w r e : ℝ) * decode v e := by
  simpa only [Row.realValue,row,decode,Equiv.symm_apply_apply] using
    (coordinateEquiv n).sum_comp (fun e => (coefficients w r e : ℝ) * decode v e)

private theorem sum_ite_neg (x : Pair n → ℝ) (p : Pair n → Prop) [DecidablePred p] :
    (∑ e, if p e then -x e else 0) = -(∑ e, if p e then x e else 0) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem label_iff_inequality (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℝ)
    (r : Constraint n) :
    LabelHolds ε w K x r ↔
      (∑ e, (coefficients w r e : ℝ) * x e) ≤ (bound ε K r : ℝ) := by
  cases r with
  | lower e => simp [LabelHolds,coefficients,bound,apply_ite,ite_mul]
  | upper e => simp [LabelHolds,coefficients,bound,apply_ite,ite_mul]
  | degreeLower v =>
    simp only [LabelHolds,coefficients,bound,Rat.cast_sub,Rat.cast_one,
      apply_ite,Rat.cast_neg,Rat.cast_zero,ite_mul,neg_one_mul,zero_mul]
    rw [sum_ite_neg]
    change 1 - (ε : ℝ) ≤ (completeGraph n).degree x v ↔
      -((completeGraph n).degree x v) ≤ (ε : ℝ) - 1
    constructor <;> intro h <;> linarith
  | degreeUpper v =>
    simp [LabelHolds,coefficients,bound,apply_ite,ite_mul,LooplessGraph.degree,
      LooplessGraph.Incident,completeGraph]
    rfl
  | objective =>
    simp only [LabelHolds,coefficients,bound,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]
    change (K : ℝ) - 1/4 ≤ WeightedPerfectGeometry.score w x ↔
      -(WeightedPerfectGeometry.score w x) ≤ 1/4 - (K : ℝ)
    constructor <;> intro h <;> linarith
  | oddCut S =>
    simp only [LabelHolds,coefficients,bound,Rat.cast_sub,Rat.cast_one,
      apply_ite,Rat.cast_neg,Rat.cast_zero,ite_mul,neg_one_mul,zero_mul]
    rw [sum_ite_neg]
    have hc : (∑ e, if PairMatrixBridge.cross S e then x e else 0) =
        (completeGraph n).cutMass x S := by
      unfold LooplessGraph.cutMass LooplessGraph.cut
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rfl
    rw [hc]
    constructor <;> intro h <;> linarith

theorem row_realHolds (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n)
    (v : Fin (dimension n) → ℝ) :
    (row ε w K r).RealHolds v ↔ LabelHolds ε w K (decode v) r := by
  change (row ε w K r).realValue v ≤ (bound ε K r : ℝ) ↔ _
  rw [row_realValue]
  exact (label_iff_inequality ε w K (decode v) r).symm

theorem relaxedFeasible_iff_labels (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (x : Pair n → ℝ) :
    WeightedPerfectGeometry.RelaxedFeasible w K (ε : ℝ) x ↔
      ∀ r, Admissible r → LabelHolds ε w K x r := by
  constructor
  · intro h r hr
    cases r with
    | lower e => exact (h.1 e).1
    | upper e => exact (h.1 e).2
    | degreeLower v =>
      have hh := (abs_le.mp (h.2.1 v)).1
      change 1 - (ε : ℝ) ≤ (completeGraph n).degree x v
      linarith
    | degreeUpper v =>
      have hh := (abs_le.mp (h.2.1 v)).2
      change (completeGraph n).degree x v ≤ 1 + (ε : ℝ)
      linarith
    | objective => exact h.2.2.2
    | oddCut S => exact h.2.2.1 S hr
  · intro h
    refine ⟨fun e => ⟨h (.lower e) trivial,h (.upper e) trivial⟩,?_,?_,?_⟩
    · intro v
      have hl := h (.degreeLower v) trivial
      have hu := h (.degreeUpper v) trivial
      change 1 - (ε : ℝ) ≤ (completeGraph n).degree x v at hl
      change (completeGraph n).degree x v ≤ 1 + (ε : ℝ) at hu
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro S hS
      exact h (.oddCut S) hS
    · exact h .objective trivial

theorem relaxedFeasible_iff_rows (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (v : Fin (dimension n) → ℝ) :
    WeightedPerfectGeometry.RelaxedFeasible w K (ε : ℝ) (decode v) ↔
      ∀ r ∈ valid ε w K, r.RealHolds v := by
  rw [relaxedFeasible_iff_labels]
  constructor
  · intro h r hr
    obtain ⟨c,hc,rfl⟩ := hr
    exact (row_realHolds ε w K c v).mpr (h c hc)
  · intro h c hc
    exact (row_realHolds ε w K c v).mp (h _ ⟨c,hc,rfl⟩)

theorem rational_feasible_cast (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (v : Fin (dimension n) → ℚ)
    (hv : ∀ r ∈ valid ε w K, r.Holds v) :
    WeightedPerfectGeometry.RelaxedFeasible w K (ε : ℝ)
      (decode (fun i => (v i : ℝ))) := by
  apply (relaxedFeasible_iff_rows ε w K _).mpr
  intro r hr
  exact (r.realHolds_cast v).mpr (hv r hr)

end UnifiedPSD.MatchingGeometryRows
