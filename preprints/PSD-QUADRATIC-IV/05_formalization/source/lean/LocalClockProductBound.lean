import LocalClockConditionalQ

/-! # The conditional product bound for a matching of active edges -/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace UnifiedPSD.LocalClockProductBound

open GraphPairCapacity GraphLocalClockState LocalClockConditionalQ

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem conditionalMarginal_nonneg (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) : 0 ≤ conditionalMarginal G x S e := by
  rw [← conditionalQ_mean G x hx S e]
  exact integral_nonneg (conditionalQ_nonneg G x (fun e => (hx e).le) S e)

theorem factor_sq_integrable (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun clock => (1 + a * conditionalQ G x S e clock) ^ (2 : ℕ))
      (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  apply (integrable_const ((1 + a) ^ (2 : ℕ))).mono'
    ((measurable_const.add (measurable_const.mul
      (measurable_conditionalQ G x S e))).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun clock => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hq0 := conditionalQ_nonneg G x (fun e => (hx e).le) S e clock
    have hq1 := conditionalQ_le_one G x S e clock
    have h0 : 0 ≤ 1 + a * conditionalQ G x S e clock := by positivity
    have h1 : 1 + a * conditionalQ G x S e clock ≤ 1 + a := by nlinarith
    exact pow_le_pow_left₀ h0 h1 2)

theorem factor_sq_integral (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) (a : ℝ) :
    (∫ clock, (1 + a * conditionalQ G x S e clock) ^ (2 : ℕ)
      ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) =
      1 + 2 * a * conditionalMarginal G x S e + a ^ 2 *
        (∫ clock, conditionalQ G x S e clock ^ (2 : ℕ)
          ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  have he : (fun clock => (1 + a * conditionalQ G x S e clock) ^ (2 : ℕ)) =
      fun clock => 1 + (2 * a) * conditionalQ G x S e clock +
        a ^ 2 * conditionalQ G x S e clock ^ (2 : ℕ) := by
    funext clock
    ring
  have hi : Integrable (fun clock => 1 + (2 * a) * conditionalQ G x S e clock)
      (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) :=
    (integrable_const (1 : ℝ)).add ((conditionalQ_integrable G x hx S e).const_mul (2 * a))
  rw [he, integral_add hi
    ((conditionalQ_sq_integrable G x hx S e).const_mul (a ^ 2)),
    integral_add (integrable_const (1 : ℝ))
      ((conditionalQ_integrable G x hx S e).const_mul (2 * a))]
  simp [integral_const_mul, conditionalQ_mean G x hx S e]

theorem factor_L2_le_exp (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (∫ clock, (1 + a * conditionalQ G x S e clock) ^ (2 : ℕ)
      ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) ≤
      Real.exp (a * conditionalMarginal G x S e) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [factor_sq_integral G x hx S e a, ← Real.exp_nat_mul]
  have hp := conditionalMarginal_nonneg G x hx S e
  have h2 := mul_le_mul_of_nonneg_left (conditionalQ_second_le G x hx S e) (sq_nonneg a)
  have hexp := Real.quadratic_le_exp_of_nonneg
    (show 0 ≤ 2 * (a * conditionalMarginal G x S e) by positivity)
  norm_num only [Nat.cast_ofNat] at *
  nlinarith

theorem conditional_product_le (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (hS : IsMatching G S)
    (a : ↥S → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∫ clock, ∏ i : ↥S, (1 + a i * conditionalQ G x S i.val clock)
      ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) ≤
      Real.exp (∑ i : ↥S, a i * conditionalMarginal G x S i.val) := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  apply le_trans (ReadTwoReal.read_two_real
    (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))
    (fun i : ↥S => fun clock => 1 + a i * conditionalQ G x S i.val clock)
    (fun i => measurable_const.add (measurable_const.mul
      (measurable_conditionalQ G x S i.val)))
    (fun i clock => by
      have := conditionalQ_nonneg G x (fun e => (hx e).le) S i.val clock
      have := ha i
      positivity)
    (fun i => factor_sq_integrable G x hx S i.val (a i) (ha i))
    (fun i => outsideConf G S i.val)
    (fun i c d h => by rw [conditionalQ_depends G x S i.val c d h])
    (conditionalQ_read_two G S hS))
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.sqrt_nonneg _
  · intro i _
    exact factor_L2_le_exp G x hx S i.val (a i) (ha i)

end

end UnifiedPSD.LocalClockProductBound
