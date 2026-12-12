import GraphLocalClockState
import ExponentialMinimum
import ReadTwoReal

/-! # Conditional selection probabilities and their read-two moments -/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace UnifiedPSD.LocalClockConditionalQ

open GraphPairCapacity GraphLocalClockState ExponentialMoments ExponentialMinimum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def outsideConf (S : Finset G.edgeSet) (e : G.edgeSet) : Finset {f : G.edgeSet // f ∉ S} :=
  Finset.univ.filter (fun f => Conflict G e f.val)

def conditionalQ (x : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet)
    (clock : {f : G.edgeSet // f ∉ S} → ℝ) : ℝ :=
  if h : (outsideConf G S e).Nonempty then
    Q (x e) (minimum (outsideConf G S e) h clock) else 1

def outsideRate (x : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet) : ℝ :=
  ∑ f ∈ outsideConf G S e, x f.val

def conditionalMarginal (x : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet) : ℝ :=
  x e / (outsideRate G x S e + x e)

theorem conditionalQ_nonneg (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) (clock : {f : G.edgeSet // f ∉ S} → ℝ) :
    0 ≤ conditionalQ G x S e clock := by
  unfold conditionalQ
  split_ifs
  · exact Q_nonneg (hx e) _
  · exact zero_le_one

theorem conditionalQ_le_one (x : G.edgeSet → ℝ) (S : Finset G.edgeSet)
    (e : G.edgeSet) (clock : {f : G.edgeSet // f ∉ S} → ℝ) : conditionalQ G x S e clock ≤ 1 := by
  unfold conditionalQ
  split_ifs
  · exact Q_le_one _ _
  · exact le_rfl

theorem measurable_conditionalQ (x : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet) :
    Measurable (conditionalQ G x S e) := by
  unfold conditionalQ
  split_ifs
  · exact (measurable_Q _).comp (continuous_minimum _ _).measurable
  · exact measurable_const

theorem conditionalQ_depends (x : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet)
    (a b : {f : G.edgeSet // f ∉ S} → ℝ) (hab : ∀ j ∈ outsideConf G S e, a j = b j) :
    conditionalQ G x S e a = conditionalQ G x S e b := by
  unfold conditionalQ
  split_ifs
  · congr 1
    exact Finset.inf'_congr _ rfl hab
  · rfl

theorem conditionalQ_read_two (S : Finset G.edgeSet) (hS : IsMatching G S)
    (j : {f : G.edgeSet // f ∉ S}) :
    (Finset.univ.filter (fun i : ↥S => j ∈ outsideConf G S i.val)).card ≤ 2 := by
  apply le_trans _ (conflicting_matching_card_le_two G S hS j.val)
  apply Finset.card_le_card_of_injOn (fun i : ↥S => i.val)
  · intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hh).2⟩
  · intro i _ k _ hik
    exact Subtype.ext hik

theorem conditionalQ_integrable (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) :
    Integrable (conditionalQ G x S e) (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  apply (integrable_const (1 : ℝ)).mono' (measurable_conditionalQ G x S e).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun clock => by
    rw [Real.norm_eq_abs, abs_of_nonneg (conditionalQ_nonneg G x (fun e => (hx e).le) S e clock)]
    exact conditionalQ_le_one G x S e clock)

theorem conditionalQ_sq_integrable (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) :
    Integrable (fun clock => conditionalQ G x S e clock ^ (2 : ℕ))
      (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  apply (integrable_const (1 : ℝ)).mono' ((measurable_conditionalQ G x S e).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun clock => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [conditionalQ_nonneg G x (fun e => (hx e).le) S e clock,
      conditionalQ_le_one G x S e clock])

theorem conditionalQ_mean (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) :
    (∫ clock, conditionalQ G x S e clock
      ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) = conditionalMarginal G x S e := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  unfold conditionalQ
  split_ifs with h
  · exact minimum_Q_mean (fun j : {f : G.edgeSet // f ∉ S} => x j.val) (fun j => hx j.val)
      (outsideConf G S e) h (hx e).le
  · have he : outsideConf G S e = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [conditionalMarginal, outsideRate, he, (hx e).ne']

theorem conditionalQ_second_le (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet) :
    (∫ clock, conditionalQ G x S e clock ^ (2 : ℕ)
      ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val))) ≤
        2 * conditionalMarginal G x S e ^ 2 := by
  let : ∀ j : {f : G.edgeSet // f ∉ S}, IsProbabilityMeasure (expMeasure (x j.val)) :=
    fun j => isProbabilityMeasure_expMeasure (hx j.val)
  unfold conditionalQ
  split_ifs with h
  · rw [minimum_Q_second_moment (fun j : {f : G.edgeSet // f ∉ S} => x j.val) (fun j => hx j.val)
      (outsideConf G S e) h (hx e).le]
    have hs : 0 < outsideRate G x S e := Finset.sum_pos (fun j _ => hx j.val) h
    change 2 * x e ^ 2 / ((outsideRate G x S e + x e) * (outsideRate G x S e + 2 * x e)) ≤
      2 * (x e / (outsideRate G x S e + x e)) ^ 2
    rw [← Q_second_moment hs (hx e).le]
    exact Q_second_moment_le_twice_mean_sq hs (hx e).le
  · have he : outsideConf G S e = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [conditionalMarginal, outsideRate, he, (hx e).ne']

end

end UnifiedPSD.LocalClockConditionalQ
