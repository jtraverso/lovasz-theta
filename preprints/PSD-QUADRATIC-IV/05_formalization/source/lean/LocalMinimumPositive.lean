import LocalClockProductBound
import LocalClockRates
import ActivityCompression
import FiniteProbabilityPushforward

/-! # One fixed Poisson local-minimum law for arbitrary positive edge rates -/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace UnifiedPSD.LocalMinimumPositive

open GraphPairCapacity GraphLocalClockState LocalClockConditionalQ LocalClockProductBound
open LocalClockConditionalExpectation LocalClockRates ActivityCompression FiniteProbabilityPushforward

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem singleton_isMatching (e : G.edgeSet) : IsMatching G {e} := by
  intro f hf g hg hfg
  simp only [Finset.mem_coe, Finset.mem_singleton] at hf hg
  exact (hfg (hf.trans hg.symm)).elim

theorem singleton_generating (e : G.edgeSet) (c a : ℝ) (clock : G.edgeSet → ℝ) :
    matchingGenerating G {e} (fun _ => c) (fun _ => a) clock =
      c + a * (if e ∈ localMinSet G clock then 1 else 0) := by
  unfold matchingGenerating
  rw [← Finset.prod_subtype {e} (fun _ => Iff.rfl)
    (fun f : G.edgeSet => c + a * (if f ∈ localMinSet G clock then 1 else 0))]
  simp

theorem localMin_marginal (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e) (e : G.edgeSet) :
    (Measure.pi (fun f => expMeasure (x f))).real {clock | e ∈ localMinSet G clock} =
      raceMarginal G x e := by
  have hh := conditional_expectation_identity G x hx {e} (singleton_isMatching G e)
    (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => le_rfl) (fun _ => zero_le_one)
  simp_rw [singleton_generating, zero_add, one_mul] at hh
  have hc (outside : {f : G.edgeSet // f ∉ ({e} : Finset G.edgeSet)} → ℝ) :
      (∏ i : ↥({e} : Finset G.edgeSet), conditionalQ G x {e} i.val outside) =
        conditionalQ G x {e} e outside := by
    rw [← Finset.prod_subtype {e} (fun _ => Iff.rfl)
      (fun f : G.edgeSet => conditionalQ G x {e} f outside)]
    simp
  simp_rw [hc] at hh
  rw [conditionalQ_mean G x hx {e} e,
    conditionalMarginal_eq_raceMarginal G x {e} (singleton_isMatching G e) e (by simp)] at hh
  rw [← hh]
  simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
    (integral_indicator_one (μ := Measure.pi (fun f => expMeasure (x f)))
      (measurable_localMin_mem G e).setOf).symm

theorem state_product_eq_matchingGenerating (a : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e)
    (clock : G.edgeSet → ℝ) :
    (∏ e ∈ localMinSet G clock, (1 + a e)) =
      matchingGenerating G (positiveSupport a) (fun _ => 1) (fun i => a i.val) clock := by
  let S := positiveSupport a
  have hz (e : G.edgeSet) (he : e ∉ S) : a e = 0 := by
    have hn : ¬ 0 < a e := by simpa [S, positiveSupport] using he
    exact le_antisymm (le_of_not_gt hn) (ha e)
  calc
    _ = ∏ e, (if e ∈ localMinSet G clock then 1 + a e else 1) := by
      rw [Finset.prod_ite_mem]
      simp
    _ = ∏ e ∈ S, (if e ∈ localMinSet G clock then 1 + a e else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro e _ he
      simp [hz e he]
    _ = ∏ i : ↥S, (if i.val ∈ localMinSet G clock then 1 + a i.val else 1) :=
      Finset.prod_subtype S (fun _ => Iff.rfl) _
    _ = _ := by
      unfold matchingGenerating
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> simp

omit [DecidableEq V] in
theorem support_weighted_sum (a p : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e) :
    (∑ i : ↥(positiveSupport a), a i.val * p i.val) = ∑ e, p e * a e := by
  rw [← Finset.sum_subtype (positiveSupport a) (fun _ => Iff.rfl) (fun e => a e * p e)]
  calc
    _ = ∑ e, a e * p e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have hn : ¬ 0 < a e := by simpa [positiveSupport] using he
      have heq : a e = 0 := le_antisymm (le_of_not_gt hn) (ha e)
      simp [heq]
    _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem matching_test (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (a : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e)
    (hmatch : IsMatching G (positiveSupport a)) :
    (∫ clock, ∏ e ∈ localMinSet G clock, (1 + a e)
      ∂Measure.pi (fun e => expMeasure (x e))) ≤ Real.exp (∑ e, raceMarginal G x e * a e) := by
  simp_rw [state_product_eq_matchingGenerating G a ha]
  rw [conditional_expectation_identity G x hx (positiveSupport a) hmatch
    (fun _ => 1) (fun i => a i.val) (fun _ => zero_le_one) (fun i => ha i.val)]
  have hh := conditional_product_le G x hx (positiveSupport a) hmatch
    (fun i => a i.val) (fun i => ha i.val)
  simp_rw [conditionalMarginal_eq_raceMarginal G x (positiveSupport a) hmatch
    _ (Subtype.prop _)] at hh
  rw [support_weighted_sum G a (raceMarginal G x) ha] at hh
  exact hh

/-- The masses are the pushforward of independent exponential clocks.
All activity tests hold for this one fixed matching distribution. -/
def positiveRateLocalMinLaw (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e) :
    PoissonRankTwo.FinitePoissonLaw (fun s : MatchingState G => s.val) (raceMarginal G x) := by
  let : ∀ e, IsProbabilityMeasure (expMeasure (x e)) := fun e => isProbabilityMeasure_expMeasure (hx e)
  let μ := Measure.pi (fun e => expMeasure (x e))
  let w := weight μ (localMinState G)
  refine ⟨w, weight_nonneg μ (localMinState G),
    weight_sum μ (localMinState G) (measurable_localMin_fiber G), ?_, ?_⟩
  · intro e
    rw [marginal_eq μ (localMinState G) (measurable_localMin_fiber G)]
    exact localMin_marginal G x hx e
  · apply poisson_of_matching_tests (EdgeCompatible G) w
      (fun s : MatchingState G => s.val) (fun s => s.property)
      (raceMarginal G x) (raceMarginal_pos G x hx)
    intro a ha hmatch
    rw [expectation_eq μ (localMinState G) (measurable_localMin_fiber G)]
    exact matching_test G x hx a ha hmatch

theorem poissonAdmissible_raceMarginal (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e) :
    PoissonAdmissible G (raceMarginal G x) := ⟨positiveRateLocalMinLaw G x hx⟩

end

end UnifiedPSD.LocalMinimumPositive
