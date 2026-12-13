import MatchingOracleEllipsoid
import MatchingGeometryRows
import WeightedPerfectParameters

/-! Exact weighted perfect-matching decision from the actual rational
separation program and ellipsoid iteration. The parameters, initial
radius and iteration count are functions of the input. No matching,
separation oracle or interior point is an input to the program. -/

namespace UnifiedPSD.WeightedPerfectDecision

open OAI.BinaryMatching OAI.MatchingEntropy
open OAI.MetricKMedianRecovery.RationalLinearFeasibility
open OAI.MetricKMedianRecovery.Ellipsoid
open RationalMatchingCoordinates WeightedPerfectParameters WeightedPerfectGeometry

variable {n : ℕ}

def solution (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) :
    Option (Fin (dimension n) → ℚ) :=
  MatchingOracleEllipsoid.solve (epsilon w) w K heven (by omega)
    (dimension n : ℚ) (radiusBits w) (dimension n)

def decideThreshold (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) : Bool :=
  (solution w K heven hn).isSome

theorem solution_sound (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (v : Fin (dimension n) → ℚ) (hv : solution w K heven hn = some v) :
    ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M := by
  have hrows := MatchingOracleEllipsoid.solve_rows_sound (epsilon w) w K
    heven (by omega) (dimension n : ℚ) (radiusBits w) (dimension n) v hv
  exact integer_gap_explicit hn heven w K _
    (MatchingGeometryRows.rational_feasible_cast (epsilon w) w K v hrows)

theorem solution_complete (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (hM : ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M) :
    ∃ v, solution w K heven hn = some v := by
  have hd : 2 ≤ dimension n := dimension_ge_two (by omega)
  have hd1 : 1 ≤ dimension n := by omega
  have hR : (1 : ℚ) ≤ (dimension n : ℚ) := by exact_mod_cast hd1
  have hRp : (((dimension n : ℕ) : ℚ) : ℝ) ≤ (2 : ℝ) ^ dimension n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := dimension n)).le
  have hρ := rho_pos hn w
  have hρbits : 1 / (rho w : ℝ) ≤ (2 : ℝ) ^ radiusBits w := by
    simpa only [one_div] using inverse_radius_bit_bound hn w
  obtain ⟨y,hy⟩ := matching_has_feasible_cube hn heven w K hM
  let z : Fin (dimension n) → ℝ := encode y
  have hnear (a : ℝ) (ha : |a| ≤ (rho w : ℝ)) (i : Fin (dimension n)) :
      ∀ e, |decode (z + a • Pi.single i 1) e - y e| ≤ (rho w : ℝ) := by
    intro e
    by_cases he : (coordinateEquiv n).symm e = i
    · have hei : coordinateEquiv n i = e := by
        rw [← he,Equiv.apply_symm_apply]
      simpa [z,decode,encode,Pi.single_apply,he,hei] using ha
    · simpa [z,decode,encode,Pi.single_apply,he] using hρ.le
  have hfeas (a : ℝ) (ha : |a| ≤ (rho w : ℝ)) (i : Fin (dimension n)) :
      RelaxedFeasible w K (epsilon w) (decode (z + a • Pi.single i 1)) :=
    hy _ (hnear a ha i)
  have hcenter : RelaxedFeasible w K (epsilon w) (decode z) := by
    apply hy
    intro e
    simp only [z,decode_encode,sub_self,abs_zero]
    exact hρ.le
  have hinitial (v : Fin (dimension n) → ℝ)
      (hv : RelaxedFeasible w K (epsilon w) (decode v)) :
      quad (realMatrix (initialState (dimension n) (dimension n : ℚ)).shape)⁻¹
        (v - realVector (initialState (dimension n) (dimension n : ℚ)).center) ≤ 1 := by
    refine initial_contains_box (dimension n) hd1 (dimension n : ℚ)
      (lt_of_lt_of_le (by norm_num) hR) 1 (by norm_num) (by simp) v ?_
    intro i
    have hb := hv.1 (coordinateEquiv n i)
    simp only [decode,Equiv.symm_apply_apply] at hb
    exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
  have hp : |(rho w : ℝ)| ≤ (rho w : ℝ) := by rw [abs_of_pos hρ]
  have hm : |-(rho w : ℝ)| ≤ (rho w : ℝ) := by rw [abs_neg,abs_of_pos hρ]
  apply OracleEllipsoid.weakSolve_complete_diameters
    (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))
    hd (dimension n : ℚ) hR (radiusBits w) (dimension n) (rho w : ℝ)
    hρ hRp hρbits z
  · exact (MatchingGeometryRows.relaxedFeasible_iff_rows (epsilon w) w K z).mp hcenter
  · intro i
    exact ⟨(MatchingGeometryRows.relaxedFeasible_iff_rows (epsilon w) w K _).mp
        (hfeas (rho w) hp i),
      (MatchingGeometryRows.relaxedFeasible_iff_rows (epsilon w) w K _).mp
        (hfeas (-(rho w : ℝ)) hm i)⟩
  · intro i
    exact ⟨hinitial _ (hfeas (rho w) hp i),
      hinitial _ (hfeas (-(rho w : ℝ)) hm i)⟩

/-- The executable Boolean decides existence of an actual perfect matching
at the integer threshold, for arbitrary signed integer weights. -/
theorem decideThreshold_correct (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) :
    decideThreshold w K heven hn = true ↔
      ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M := by
  constructor
  · intro h
    cases hv : solution w K heven hn with
    | none => simp [decideThreshold,hv] at h
    | some v => exact solution_sound w K heven hn v hv
  · intro h
    obtain ⟨v,hv⟩ := solution_complete w K heven hn h
    simp [decideThreshold,hv]

/-- Exact outer-loop iteration budget. Its per-iteration binary runtime
and the global machine-cost composition are separate obligations. -/
theorem iteration_budget (w : Pair n → ℤ) :
    OracleEllipsoid.iterationBudget (dimension n) (radiusBits w) (dimension n) =
      2 * dimension n * (dimension n * dimension n +
        2 * dimension n * (radiusBits w + dimension n) + 1) := rfl

end UnifiedPSD.WeightedPerfectDecision
