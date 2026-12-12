import WeightedPerfectGeometry
import WeightedPerfectNumerics

/-! # Effective rational parameters for the weighted matching decision gap

All constants are functions of the actual integer input weights. The
numeric side conditions of feasibility repair and of the feasible cube
are discharged here, rather than supplied to the decision theorem.
-/

open scoped BigOperators

namespace UnifiedPSD.WeightedPerfectParameters

open OAI.BinaryMatching OAI.MatchingEntropy WeightedPerfectGeometry

variable {n : ℕ}

def weightBudget (w : Pair n → ℤ) : ℕ := 1 + ∑ e, (w e).natAbs

def epsilon (w : Pair n → ℤ) : ℚ :=
  WeightedPerfectNumerics.toleranceQ n (weightBudget w)

def rho (w : Pair n → ℤ) : ℚ :=
  WeightedPerfectNumerics.radiusQ n (weightBudget w)

def inverseRadiusBound (w : Pair n → ℤ) : ℕ :=
  WeightedPerfectNumerics.inverseRadius n (weightBudget w)

def radiusBits (w : Pair n → ℤ) : ℕ := (inverseRadiusBound w).size

theorem one_le_weightBudget (w : Pair n → ℤ) : 1 ≤ weightBudget w := by
  unfold weightBudget
  omega

theorem weightBudget_cast (w : Pair n → ℤ) :
    (weightBudget w : ℝ) = 1 + weightMass w := by
  simp [weightBudget, weightMass, Nat.cast_natAbs]

theorem weightMass_le_weightBudget (w : Pair n → ℤ) :
    weightMass w ≤ (weightBudget w : ℝ) := by
  rw [weightBudget_cast]
  linarith

theorem epsilon_formula (w : Pair n → ℤ) :
    epsilon w = 1 / (8 * (2 + 10 * (n : ℚ) ^ 2) * (weightBudget w : ℚ)) := by
  simp [epsilon, WeightedPerfectNumerics.toleranceQ, WeightedPerfectNumerics.repairConstant]

theorem rho_formula (w : Pair n → ℤ) : rho w = epsilon w / (2 * (n : ℚ) ^ 2) := rfl

theorem inverseRadiusBound_formula (w : Pair n → ℤ) :
    inverseRadiusBound w = 16 * n ^ 2 * (2 + 10 * n ^ 2) * weightBudget w := rfl

/-- Exact side conditions for the integer-gap and neighborhood theorems. -/
theorem parameter_bounds (hn : 4 ≤ n) (w : Pair n → ℤ) :
    0 < (epsilon w : ℝ) ∧ (epsilon w : ℝ) ≤ 1 ∧
    (2 + 10 * (n : ℝ) ^ 2) * (epsilon w : ℝ) * weightMass w ≤ 1 / 4 ∧
    0 < (rho w : ℝ) ∧ (rho w : ℝ) ≤ (epsilon w : ℝ) / (2 * (n : ℝ)) ∧
    (n : ℝ) ^ 2 * (rho w : ℝ) ≤ (epsilon w : ℝ) ∧
    ((epsilon w : ℝ) + (rho w : ℝ)) * weightMass w ≤ 1 / 4 ∧
    (rho w : ℝ)⁻¹ = (inverseRadiusBound w : ℝ) ∧
    (rho w : ℝ)⁻¹ ≤ (2 : ℝ) ^ radiusBits w := by
  have hB := one_le_weightBudget w
  have hmass := weightMass_le_weightBudget w
  simp only [epsilon, rho, WeightedPerfectNumerics.toleranceQ_cast,
    WeightedPerfectNumerics.radiusQ_cast, inverseRadiusBound, radiusBits]
  refine ⟨WeightedPerfectNumerics.tolerance_pos n _ hB,
    WeightedPerfectNumerics.tolerance_le_one n _ hB, ?_,
    WeightedPerfectNumerics.radius_pos n _ hn hB,
    WeightedPerfectNumerics.radius_coordinate_bound n _ hn hB,
    WeightedPerfectNumerics.radius_cut_bound n _ hn hB,
    WeightedPerfectNumerics.score_budget n _ hn hB _ (weightMass_nonneg w) hmass,
    WeightedPerfectNumerics.inverse_radius n _ hn hB,
    WeightedPerfectNumerics.inverse_radius_bit_bound n _ hn hB⟩
  exact (WeightedPerfectNumerics.repair_budget n _ hB _ hmass).trans (by norm_num)

theorem epsilon_pos (hn : 4 ≤ n) (w : Pair n → ℤ) : 0 < (epsilon w : ℝ) :=
  (parameter_bounds hn w).1

theorem rho_pos (hn : 4 ≤ n) (w : Pair n → ℤ) : 0 < (rho w : ℝ) :=
  (parameter_bounds hn w).2.2.2.1

theorem inverse_radius (hn : 4 ≤ n) (w : Pair n → ℤ) :
    (rho w : ℝ)⁻¹ = (16 * n ^ 2 * (2 + 10 * n ^ 2) * weightBudget w : ℕ) := by
  simpa only [inverseRadiusBound_formula] using (parameter_bounds hn w).2.2.2.2.2.2.2.1

theorem inverse_radius_bit_bound (hn : 4 ≤ n) (w : Pair n → ℤ) :
    (rho w : ℝ)⁻¹ ≤ (2 : ℝ) ^ radiusBits w :=
  (parameter_bounds hn w).2.2.2.2.2.2.2.2

/-- Feasibility of the concrete relaxed system gives an actual matching of
the required integer weight, with every repair parameter discharged. -/
theorem integer_gap_explicit (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℝ)
    (hx : RelaxedFeasible w K (epsilon w) x) :
    ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M := by
  have h := parameter_bounds hn w
  exact integer_gap hn heven w K (epsilon w) h.1.le h.2.2.1 x hx

/-- Every actual matching at the threshold supplies a whole positive-radius
cube satisfying the concrete relaxed inequalities. -/
theorem neighborhood_feasible_explicit (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ) (M : (completeGraph n).Matching)
    (hM : K ≤ matchingScore w M) (x : Pair n → ℝ)
    (hx : ∀ e, |x e - center M (epsilon w) e| ≤ (rho w : ℝ)) :
    RelaxedFeasible w K (epsilon w) x := by
  obtain ⟨hε, hε1, _, hρ, hρcoord, hρcut, hscore, _, _⟩ := parameter_bounds hn w
  exact neighborhood_feasible hn heven w K M hM (epsilon w) (rho w)
    hε hε1 hρ.le hρcoord hρcut hscore x hx

theorem matching_has_feasible_cube (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ)
    (hM : ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M) :
    ∃ y : Pair n → ℝ, ∀ x : Pair n → ℝ,
      (∀ e, |x e - y e| ≤ (rho w : ℝ)) → RelaxedFeasible w K (epsilon w) x := by
  obtain ⟨M, hM⟩ := hM
  exact ⟨center M (epsilon w), fun x hx =>
    neighborhood_feasible_explicit hn heven w K M hM x hx⟩

theorem relaxedFeasible_iff_matching (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ) :
    (∃ x : Pair n → ℝ, RelaxedFeasible w K (epsilon w) x) ↔
      ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M := by
  constructor
  · rintro ⟨x, hx⟩
    exact integer_gap_explicit hn heven w K x hx
  · intro hM
    obtain ⟨y, hy⟩ := matching_has_feasible_cube hn heven w K hM
    refine ⟨y, hy y ?_⟩
    intro e
    simpa using (rho_pos hn w).le

end UnifiedPSD.WeightedPerfectParameters
