import CappedTwoSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Power objectives and the two-row reduction

Signed coefficients are handled by deleting negative coordinates after a
convex maximum for their positive parts. Two successive applications give
the support reduction used for width-two retention.
-/

open scoped BigOperators

namespace UnifiedPSD.CappedPowerSupport

open CappedTwoSupport

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def powerSum (c : I → ℝ) (p : ℝ) (y : I → ℝ) : ℝ := ∑ i, c i * y i ^ p

omit [DecidableEq I] in
theorem powerSum_continuous (c : I → ℝ) (p : ℝ) (hp : 0 ≤ p) :
    Continuous (powerSum c p) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((Real.continuous_rpow_const hp).comp (continuous_apply i))

omit [DecidableEq I] in
theorem powerSum_convex (x c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ (cappedSimplex x) (powerSum c p) := by
  refine ⟨cappedSimplex_convex x, ?_⟩
  intro u hu v hv a b ha hb hab
  change (∑ i, c i * (a * u i + b * v i) ^ p) ≤
    a * (∑ i, c i * u i ^ p) + b * (∑ i, c i * v i ^ p)
  calc
    _ ≤ ∑ i, c i * (a * u i ^ p + b * v i ^ p) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hc i)
      exact (convexOn_rpow hp).2 (hu.1 i).1 (hv.1 i).1 ha hb hab
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- The signed power objective has a no-smaller value on a row with at most
two positive entries. Feasibility includes all caps and the total budget. -/
theorem exists_two_supported_power_sum (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxs : (∑ i, x i) ≤ 1) (y : I → ℝ) (hy : y ∈ cappedSimplex x)
    (c : I → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    ∃ q : I → ℝ, q ∈ cappedSimplex x ∧ powerSum c p y ≤ powerSum c p q ∧
      (positiveSupport q).card ≤ 2 := by
  let cp : I → ℝ := fun i => max (c i) 0
  have hcp : ∀ i, 0 ≤ cp i := fun i => le_max_right _ _
  obtain ⟨q₀, hq₀, hgain, hsupp⟩ := exists_two_supported_max x hx hxs y hy (powerSum cp p)
    (powerSum_continuous cp p (by linarith)) (powerSum_convex x cp hcp p hp)
  let q : I → ℝ := fun i => if 0 ≤ c i then q₀ i else 0
  have hqnonneg : ∀ i, 0 ≤ q i := by
    intro i
    dsimp [q]
    split_ifs
    · exact (hq₀.1 i).1
    · exact le_rfl
  have hqle : ∀ i, q i ≤ q₀ i := by
    intro i
    dsimp [q]
    split_ifs
    · exact le_rfl
    · exact (hq₀.1 i).1
  have hq : q ∈ cappedSimplex x :=
    ⟨fun i => ⟨hqnonneg i, (hqle i).trans (hq₀.1 i).2⟩,
      (Finset.sum_le_sum (fun i _ => hqle i)).trans hq₀.2⟩
  have hinput : powerSum c p y ≤ powerSum cp p y := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hy.1 i).1 p)
  have heq : powerSum c p q = powerSum cp p q₀ := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ c i
    · simp only [q, hi, ite_true, cp, max_eq_left hi]
    · have hneg : c i ≤ 0 := le_of_not_ge hi
      simp only [q, hi, ite_false, cp, max_eq_right hneg,
        Real.zero_rpow (by linarith : p ≠ 0), mul_zero, zero_mul]
  have hsub : positiveSupport q ⊆ positiveSupport q₀ := by
    intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).trans_le (hqle i)⟩
  exact ⟨q, hq, by rw [heq]; exact hinput.trans hgain, (Finset.card_le_card hsub).trans hsupp⟩

def rowMass (t p : ℝ) (x : I → ℝ) : ℝ := ∑ i, t * x i ^ p

def twoRowValue (t p : ℝ) (x y : I → ℝ) : ℝ :=
  rowMass t p x + rowMass t p y - 2 * rowMass t p x * rowMass t p y +
    2 * ∑ i, (t * x i ^ p) * (t * y i ^ p)

omit [DecidableEq I] in
theorem twoRowValue_symm (t p : ℝ) (x y : I → ℝ) :
    twoRowValue t p x y = twoRowValue t p y x := by
  unfold twoRowValue
  have hsum : (∑ i, (t * x i ^ p) * (t * y i ^ p)) =
      ∑ i, (t * y i ^ p) * (t * x i ^ p) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hsum]
  ring

omit [DecidableEq I] in
theorem twoRowValue_powerSum (t p : ℝ) (x y : I → ℝ) :
    twoRowValue t p x y = rowMass t p x +
      powerSum (fun i => t * (1 - 2 * rowMass t p x + 2 * t * x i ^ p)) p y := by
  unfold twoRowValue powerSum
  have hterm : ∀ i, t * (1 - 2 * rowMass t p x + 2 * t * x i ^ p) * y i ^ p =
      t * y i ^ p - 2 * rowMass t p x * (t * y i ^ p) +
        2 * ((t * x i ^ p) * (t * y i ^ p)) := by intro i; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold rowMass
  simp only [← Finset.mul_sum]
  ring

/-- Full two-row support reduction from arbitrary width: all row/column
budgets survive, the objective increases, and both rows end with support ≤2. -/
theorem exists_two_sparse_rows (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxs : (∑ i, x i) ≤ 1) (hy : y ∈ cappedSimplex x) (t p : ℝ) (hp : 1 ≤ p) :
    ∃ u v : I → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1 ∧ v ∈ cappedSimplex u ∧
      twoRowValue t p x y ≤ twoRowValue t p u v ∧
      (positiveSupport u).card ≤ 2 ∧ (positiveSupport v).card ≤ 2 := by
  obtain ⟨v, hv, hvalv, hsv⟩ := exists_two_supported_power_sum x hx hxs y hy
    (fun i => t * (1 - 2 * rowMass t p x + 2 * t * x i ^ p)) p hp
  have hv0 : ∀ i, 0 ≤ v i := fun i => (hv.1 i).1
  have hxc : x ∈ cappedSimplex v :=
    ⟨fun i => ⟨hx i, by linarith [(hv.1 i).2]⟩, hxs⟩
  obtain ⟨u, hu, hvalu, hsu⟩ := exists_two_supported_power_sum v hv0 hv.2 x hxc
    (fun i => t * (1 - 2 * rowMass t p v + 2 * t * v i ^ p)) p hp
  refine ⟨u, v, fun i => (hu.1 i).1, hu.2,
    ⟨fun i => ⟨hv0 i, by linarith [(hu.1 i).2]⟩, hv.2⟩, ?_, hsu, hsv⟩
  have h1 : twoRowValue t p x y ≤ twoRowValue t p x v := by
    rw [twoRowValue_powerSum, twoRowValue_powerSum]
    linarith
  have h2 : twoRowValue t p v x ≤ twoRowValue t p v u := by
    rw [twoRowValue_powerSum, twoRowValue_powerSum]
    linarith
  rw [twoRowValue_symm t p v x, twoRowValue_symm t p v u] at h2
  exact h1.trans h2

end

end UnifiedPSD.CappedPowerSupport
