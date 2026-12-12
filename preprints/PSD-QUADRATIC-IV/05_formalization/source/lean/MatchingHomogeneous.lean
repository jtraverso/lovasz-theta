import HomogeneousSeries
import AllocationPrinciple

/-!
# Homogeneous bounds for the actual categorical matching law

The proof compares formal coefficients before averaging the independent
local laws. Categorical inclusion domination is applied conditionally on
the local matchings, and local homogeneous bounds are then multiplied by
the formal exponential identity. The output is the same finite law used
for exact marginals and the product-Poisson comparison.
-/

open scoped BigOperators

namespace UnifiedPSD.MatchingHomogeneous

open BlockComposition MatchingGenerating PoissonRankTwo
open RankTwoHomogeneous FiniteHomogeneous HomogeneousSeries PowerSeries

noncomputable section

variable {V E B S : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype S]

theorem categorical_series_le (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (resources : E → Finset V) (color : E → B)
    (hsep : SeparatedColors resources color) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    CoeffLE (expectedSeries (categoricalState resources color) (independentWeight p) a)
      (stateSeries Finset.univ (fun e =>
        (∏ v ∈ resources e, p v (some (color e))) * a e)) := by
  intro k
  rw [coeff_expectedSeries, homogeneous_eq_inclusion, coeff_stateSeries]
  calc
    _ ≤ ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        (∏ e ∈ T, ∏ v ∈ resources e, p v (some (color e))) * ∏ e ∈ T, a e := by
      apply Finset.sum_le_sum
      intro T _
      exact mul_le_mul_of_nonneg_right (categorical_inclusion_le p hp hnorm resources color hsep T)
        (Finset.prod_nonneg (fun e _ => ha e))
    _ = _ := by simp only [elementary, Finset.prod_mul_distrib]

omit [DecidableEq B] [Fintype S] in
theorem candidate_series_by_blocks (states : B → S → Finset E)
    (x : B → S) (a : B → E → ℝ) :
    stateSeries Finset.univ (fun c : BlockCandidate states x => a c.1.1 c.1.2) =
      ∏ b, stateSeries (states b (x b)) (a b) := by
  classical
  unfold stateSeries
  rw [← Finset.prod_subtype (Finset.univ.filter
    (fun be : B × E => be.2 ∈ states be.1 (x be.1))) (by simp)
    (fun be : B × E => (1 : PowerSeries ℝ) + C (a be.1 be.2) * X)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp

omit [Fintype S] in
theorem gluedState_conditional_series (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (states : B → S → Finset E) (resources : E → Finset V)
    (hne : ∀ e, (resources e).Nonempty)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s)) (x : B → S) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    CoeffLE
      (expectedSeries (fun choice => gluedState states resources choice x) (independentWeight p) a)
      (∏ b, stateSeries (states b (x b))
        (fun e => retentionFactor p resources b e * a e)) := by
  have h := categorical_series_le p hp hnorm
    (fun c : BlockCandidate states x => resources c.1.2) (fun c => c.1.1)
    (blockCandidate_separated states resources hmatch x)
    (fun c => a c.1.2) (fun c => ha c.1.2)
  have he (choice : V → Option B) :
      stateSeries (gluedState states resources choice x) a =
        stateSeries
          (categoricalState (fun c : BlockCandidate states x => resources c.1.2)
            (fun c => c.1.1) choice) (fun c => a c.1.2) := by
    unfold stateSeries gluedState
    exact Finset.prod_image (candidate_projection_injective states resources hne choice x)
  have hexp : expectedSeries (fun choice => gluedState states resources choice x)
      (independentWeight p) a =
        expectedSeries
          (categoricalState (fun c : BlockCandidate states x => resources c.1.2) (fun c => c.1.1))
          (independentWeight p) (fun c => a c.1.2) := by
    unfold expectedSeries
    simp_rw [he]
  rw [hexp]
  have hb := candidate_series_by_blocks states x (fun b e => retentionFactor p resources b e * a e)
  rw [← hb]
  exact h

theorem glued_expected_series (p : V → Option B → ℝ) (q : B → S → ℝ)
    (states : B → S → Finset E) (resources : E → Finset V) (a : E → ℝ) :
    expectedSeries
      (fun ω : (V → Option B) × (B → S) => gluedState states resources ω.1 ω.2)
      (fun ω => independentWeight p ω.1 * independentWeight q ω.2) a =
        ∑ x : B → S, C (independentWeight q x) *
          expectedSeries (fun choice => gluedState states resources choice x) (independentWeight p) a := by
  unfold expectedSeries
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro choice _
  ring

/-- Coefficientwise composition of all homogeneous bounds. Activities are
arbitrary and nonnegative, and the conclusion concerns the actual unlabeled
output with the same independent weights as the Poisson-law constructor. -/
theorem gluedState_homogeneous (p : V → Option B → ℝ) (q : B → S → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (hq : ∀ b s, 0 ≤ q b s)
    (states : B → S → Finset E) (resources : E → Finset V)
    (hne : ∀ e, (resources e).Nonempty)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (hz : ∀ b e, 0 ≤ z b e)
    (hlocal : ∀ b (a : E → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
      homogeneous (states b) (q b) a k ≤ (∑ e, z b e * a e) ^ k / (k.factorial : ℝ))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (k : ℕ) :
    homogeneous
      (fun ω : (V → Option B) × (B → S) => gluedState states resources ω.1 ω.2)
      (fun ω => independentWeight p ω.1 * independentWeight q ω.2) a k ≤
        (∑ e, (∑ b, retentionFactor p resources b e * z b e) * a e) ^ k /
          (k.factorial : ℝ) := by
  let β := retentionFactor p resources
  let activity : B → E → ℝ := fun b e => β b e * a e
  let mass : B → ℝ := fun b => ∑ e, z b e * activity b e
  have hβ : ∀ b e, 0 ≤ β b e := retentionFactor_nonneg p hp resources
  have hact : ∀ b e, 0 ≤ activity b e := fun b e => mul_nonneg (hβ b e) (ha e)
  have hmass : ∀ b, 0 ≤ mass b := fun b =>
    Finset.sum_nonneg (fun e _ => mul_nonneg (hz b e) (hact b e))
  have hcomp : CoeffLE
      (∏ b, expectedSeries (states b) (q b) (activity b))
      (∏ b, poissonSeries (mass b)) := by
    apply coeffLE_prod Finset.univ
    · intro b _ j
      rw [coeff_expectedSeries, coeff_poissonSeries]
      exact hlocal b (activity b) (hact b) j
    · intro b _
      exact expectedSeries_nonneg (states b) (q b) (hq b) (activity b) (hact b)
    · intro b _
      exact poissonSeries_nonneg (hmass b)
  have hsum : (∑ b, mass b) = ∑ e, (∑ b, retentionFactor p resources b e * z b e) * a e := by
    dsimp [mass, activity, β]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [← coeff_expectedSeries, glued_expected_series]
  calc
    _ ≤ coeff k (∑ x : B → S, C (independentWeight q x) *
          ∏ b, stateSeries (states b (x b)) (activity b)) := by
      simp only [map_sum, coeff_C_mul]
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (gluedState_conditional_series p hp hnorm states resources hne hmatch x a ha k)
        (independentWeight_nonneg q hq x)
    _ = coeff k (∏ b, expectedSeries (states b) (q b) (activity b)) := by
      exact congrArg (coeff k)
        (independent_series_expectation q (fun b s => stateSeries (states b s) (activity b)))
    _ ≤ coeff k (∏ b, poissonSeries (mass b)) := hcomp k
    _ = _ := by rw [prod_poissonSeries, coeff_poissonSeries, hsum]

/-- Corollary 2.3 for the exact finite law constructed in Theorem 2.2. -/
theorem glueFinitePoissonLaw_homogeneous (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, FinitePoissonLaw (states b) (z b))
    (hlocal : ∀ b (a : E → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
      homogeneous (states b) (laws b).weight a k ≤
        (∑ e, z b e * a e) ^ k / (k.factorial : ℝ))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (k : ℕ) :
    homogeneous
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (glueFinitePoissonLaw p hp hnorm states left right hdistinct hmatch z laws).weight a k ≤
        (∑ e, (∑ b, p (left e) (some b) * p (right e) (some b) * z b e) * a e) ^ k /
          (k.factorial : ℝ) := by
  have h := gluedState_homogeneous p (fun b => (laws b).weight) hp hnorm
    (fun b => (laws b).nonneg) states (fun e => {left e, right e})
    (fun e => ⟨left e, by simp⟩) hmatch z
    (fun b => GeneralPairCapacity.finiteLaw_marginal_nonneg (states b) (z b) (laws b))
    hlocal a ha k
  have hb (b : B) (e : E) :
      retentionFactor p (fun e => {left e, right e}) b e =
        p (left e) (some b) * p (right e) (some b) := by
    simp [retentionFactor, hdistinct e]
  simpa only [hb, glueFinitePoissonLaw] using h

/-- The categorical-budget formulation, still for the very same law used
by `allocatedPoissonLaw` for its exact marginals and Poisson tests. -/
theorem allocatedPoissonLaw_homogeneous (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, FinitePoissonLaw (states b) (z b))
    (hlocal : ∀ b (a : E → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
      homogeneous (states b) (laws b).weight a k ≤
        (∑ e, z b e * a e) ^ k / (k.factorial : ℝ))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (k : ℕ) :
    homogeneous
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (AllocationPrinciple.allocatedPoissonLaw α hα hbudget
        states left right hdistinct hmatch z laws).weight a k ≤
        (∑ e, AllocationPrinciple.targetCoordinate α z left right e * a e) ^ k /
          (k.factorial : ℝ) := by
  exact glueFinitePoissonLaw_homogeneous (fun v => categoricalWeight (α v))
    (fun v => categoricalWeight_nonneg (α v) (hα v) (hbudget v))
    (fun v => categoricalWeight_sum (α v)) states left right hdistinct hmatch z laws hlocal a ha k

end

end UnifiedPSD.MatchingHomogeneous
