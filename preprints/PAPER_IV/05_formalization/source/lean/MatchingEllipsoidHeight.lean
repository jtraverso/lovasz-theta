import OracleEllipsoidHeight
import WeightedPerfectDecision

/-! Concrete binary storage bounds for every ellipsoid state reached by
`WeightedPerfectDecision.solution`, including its returned rational point. -/

namespace UnifiedPSD.MatchingEllipsoidHeight

open Matrix OAI.BinaryMatching OAI.MetricKMedianRecovery
  OAI.MetricKMedianRecovery.Ellipsoid
  OAI.MetricKMedianRecovery.RationalHeight
  OAI.MetricKMedianRecovery.RationalLinearFeasibility
  RationalMatchingCoordinates WeightedPerfectParameters
open scoped BigOperators

variable {n : ℕ}

/-- Input-dependent height for every matching cut normal. -/
def weightHeight (w : Pair n → ℤ) : ℕ := (weightBudget w).size

lemma weight_height (w : Pair n → ℤ) (e : Pair n) :
    Height (w e : ℚ) (weightHeight w) := by
  have hsum : (w e).natAbs ≤ ∑ f, (w f).natAbs :=
    Finset.single_le_sum (fun f _ => Nat.zero_le (w f).natAbs) (Finset.mem_univ e)
  have hweight : (w e).natAbs ≤ weightBudget w := by unfold weightBudget; omega
  constructor
  · simpa only [Rat.num_intCast, weightHeight] using hweight.trans (Nat.lt_size_self (weightBudget w)).le
  · simpa only [Rat.den_intCast] using
      (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2) : 1 ≤ 2 ^ weightHeight w)

lemma coefficients_height (w : Pair n → ℤ)
    (r : RationalMatchingSeparation.Constraint n) (e : Pair n) :
    Height (RationalMatchingSeparation.coefficients w r e) (weightHeight w) := by
  have hz : Height (0 : ℚ) (weightHeight w) := RationalHeight.zero _
  have ho : Height (1 : ℚ) (weightHeight w) := by
    simpa only [Nat.cast_one] using RationalHeight.natCast 1 (weightHeight w)
      (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2))
  cases r <;> simp only [RationalMatchingSeparation.coefficients]
  all_goals first
    | exact (weight_height w e).neg
    | split_ifs <;> first | exact hz | exact ho

lemma valid_row_height (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (r : Row (dimension n)) (hr : r ∈ MatchingSeparationRows.valid ε w K)
    (i : Fin (dimension n)) : Height (r.coeff i) (weightHeight w) := by
  obtain ⟨c, _, rfl⟩ := hr
  exact coefficients_height w c (coordinateEquiv n i)

/-- The exact iteration budget used by `WeightedPerfectDecision.solution`. -/
def budget (w : Pair n → ℤ) : ℕ :=
  OracleEllipsoid.iterationBudget (dimension n) (radiusBits w) (dimension n)

/-- The tolerance contributes only linearly many bits in the order and weight height. -/
theorem radiusBits_le (w : Pair n → ℤ) (hn : 1 ≤ n) :
    radiusBits w ≤ 8 + 4 * n + weightHeight w := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hrepair : 2 + 10 * n ^ 2 ≤ 16 * n ^ 2 := by omega
  have hnexp : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hfactor : 16 * n ^ 2 * (2 + 10 * n ^ 2) ≤ 2 ^ (8 + 4 * n) := by
    have h16 : 16 * (2 ^ n) ^ 2 = 2 ^ (4 + n * 2) := by
      rw [pow_add, pow_mul]
      norm_num
    calc
      16 * n ^ 2 * (2 + 10 * n ^ 2) ≤ 16 * n ^ 2 * (16 * n ^ 2) :=
        Nat.mul_le_mul_left _ hrepair
      _ ≤ 16 * (2 ^ n) ^ 2 * (16 * (2 ^ n) ^ 2) := by gcongr
      _ = 2 ^ ((4 + n * 2) + (4 + n * 2)) := by rw [h16, ← pow_add]
      _ = 2 ^ (8 + 4 * n) := by congr 1; omega
  apply Nat.size_le.mpr
  change inverseRadiusBound w < 2 ^ (8 + 4 * n + weightHeight w)
  rw [inverseRadiusBound_formula, pow_add]
  exact (Nat.mul_le_mul_right (weightBudget w) hfactor).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (weightBudget w)) (by positivity))

/-- The actual iteration count is polynomial in `n`, the dimension, and input height. -/
theorem budget_le (w : Pair n → ℤ) (hn : 1 ≤ n) :
    budget w ≤ 2 * dimension n * (dimension n * dimension n +
      2 * dimension n * (8 + 4 * n + weightHeight w + dimension n) + 1) := by
  unfold budget OracleEllipsoid.iterationBudget OracleEllipsoid.iterationBlocks
  gcongr
  exact radiusBits_le w hn

/-- A polynomial expression in the dimension, iteration budget, and input height. -/
def storageExponent (w : Pair n → ℤ) : ℕ :=
  let d := dimension n
  let h := storedShapeHeight d (budget w) d
  max h (budget w * (incrementHeight d h (weightHeight w) + 1))

/-- Explicit polynomial form of the uniform binary exponent. -/
theorem storageExponent_formula (w : Pair n → ℤ) :
    storageExponent w =
      max (3 * budget w + 5 * dimension n + 6)
        (budget w * (dimension n * (2 * dimension n + 1) *
          (3 * budget w + 5 * dimension n + weightHeight w + 7) +
          2 * dimension n * weightHeight w + 5 * dimension n + 13)) := by
  dsimp only [storageExponent, storedShapeHeight, incrementHeight, rootHeight, quadHeight, vectorHeight]
  congr 1 <;> ring

/-- Actual intermediate state of the existing weighted decision algorithm. -/
def state (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) (t : ℕ) :
    State (dimension n) :=
  OracleEllipsoid.iterate (gridDenominator (dimension n) (budget w))
    (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))
    (initialState (dimension n) (dimension n : ℚ)) t

theorem state_shape_height (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (t : ℕ) (ht : t ≤ budget w) (i j : Fin (dimension n)) :
    Height ((state w K heven hn t).shape i j) (storageExponent w) := by
  have hd : 2 ≤ dimension n := dimension_ge_two (by omega)
  have h := OracleEllipsoid.iterate_shape_Height (dimension n) (budget w)
    (dimension n) (dimension n)
    (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))
    hd (by omega) (Nat.lt_two_pow_self (n := dimension n)).le t ht i j
  exact h.mono (Nat.le_max_left _ _)

theorem state_center_height (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (t : ℕ) (ht : t ≤ budget w) (i : Fin (dimension n)) :
    Height ((state w K heven hn t).center i) (storageExponent w) := by
  have hd : 2 ≤ dimension n := dimension_ge_two (by omega)
  have h := OracleEllipsoid.iterate_center_height (dimension n) (budget w)
    (dimension n) (dimension n) (weightHeight w)
    (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))
    hd (by omega) (Nat.lt_two_pow_self (n := dimension n)).le
    (fun r hr i => valid_row_height (epsilon w) w K r hr i) t ht i
  exact h.mono ((Nat.mul_le_mul_right _ ht).trans (Nat.le_max_right _ _))

/-- Both numerator and denominator are uniformly bounded for the actual
returned feasible point. No runtime claim is inferred from this bound. -/
theorem solution_height (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (v : Fin (dimension n) → ℚ)
    (hv : WeightedPerfectDecision.solution w K heven hn = some v)
    (i : Fin (dimension n)) : Height (v i) (storageExponent w) := by
  unfold WeightedPerfectDecision.solution MatchingOracleEllipsoid.solve
    OracleEllipsoid.weakSolve at hv
  change (if OracleEllipsoid.badRow _ (state w K heven hn (budget w)).center = none
    then some (state w K heven hn (budget w)).center else none) = some v at hv
  split_ifs at hv with h
  · cases hv
    exact state_center_height w K heven hn (budget w) le_rfl i

end UnifiedPSD.MatchingEllipsoidHeight
