import LocalClockConditionalQ
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact conditioning of the local-minimum matching on outside clocks -/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace UnifiedPSD.LocalClockConditionalExpectation

open GraphPairCapacity GraphLocalClockState LocalClockConditionalQ
open ExponentialMoments ExponentialMinimum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def joinClock (S : Finset G.edgeSet) (inside : ↥S → ℝ)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) (e : G.edgeSet) : ℝ :=
  if h : e ∈ S then inside ⟨e, h⟩ else outside ⟨e, h⟩

def wins (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) (t : ℝ) : Prop :=
  ∀ j ∈ outsideConf G S e, t < outside j

instance (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) (t : ℝ) :
    Decidable (wins G S e outside t) := Classical.propDecidable _

def winIndicator (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) (t : ℝ) : ℝ :=
  if wins G S e outside t then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflict_not_mem (S : Finset G.edgeSet) (hS : IsMatching G S)
    (e : G.edgeSet) (he : e ∈ S) (f : G.edgeSet) (hf : Conflict G e f) : f ∉ S := by
  intro hfm
  exact hf.2 (hS he hfm hf.1)

theorem localMin_join_iff (S : Finset G.edgeSet) (hS : IsMatching G S)
    (e : G.edgeSet) (he : e ∈ S) (inside : ↥S → ℝ)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) :
    e ∈ localMinSet G (joinClock G S inside outside) ↔
      wins G S e outside (inside ⟨e, he⟩) := by
  simp only [localMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    have hc := (Finset.mem_filter.mp hj).2
    have hh := h j.val hc
    simpa [joinClock, he, j.property] using hh
  · intro h f hf
    have hnf := conflict_not_mem G S hS e he f hf
    have hh := h ⟨f, hnf⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    simpa [joinClock, he, hnf] using hh

theorem measurable_winIndicator (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) :
    Measurable (winIndicator G S e outside) := by
  unfold winIndicator
  apply Measurable.ite _ measurable_const measurable_const
  exact (Measurable.forall (fun j => Measurable.imp measurable_const
    (measurable_id.lt measurable_const))).setOf

theorem winIndicator_integrable (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) :
    Integrable (winIndicator G S e outside) (expMeasure (x e)) := by
  let := isProbabilityMeasure_expMeasure (hx e)
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_winIndicator G S e outside).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    unfold winIndicator
    split_ifs <;> norm_num)

theorem winIndicator_integral (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) :
    (∫ t, winIndicator G S e outside t ∂expMeasure (x e)) =
      conditionalQ G x S e outside := by
  let := isProbabilityMeasure_expMeasure (hx e)
  let := expMeasure_noAtoms (x e)
  unfold conditionalQ
  split_ifs with h
  · have he : winIndicator G S e outside =
        (Set.Iio (minimum (outsideConf G S e) h outside)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      have hh : wins G S e outside t ↔ t < minimum (outsideConf G S e) h outside :=
        (Finset.lt_inf'_iff h).symm
      simp [winIndicator, Set.indicator, hh]
    rw [he, integral_indicator_const 1 measurableSet_Iio]
    rw [measureReal_congr (Iio_ae_eq_Iic (μ := expMeasure (x e)))]
    rw [← cdf_eq_real, cdf_expMeasure_eq (hx e)]
    simp [Q, smul_eq_mul]
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have he : winIndicator G S e outside = fun _ => (1 : ℝ) := by
      funext t
      simp [winIndicator, wins, hempty]
    rw [he]
    simp

theorem one_clock_factor_integral (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (e : G.edgeSet)
    (outside : {f : G.edgeSet // f ∉ S} → ℝ) (c a : ℝ) :
    (∫ t, (c + a * winIndicator G S e outside t) ∂expMeasure (x e)) =
      c + a * conditionalQ G x S e outside := by
  let := isProbabilityMeasure_expMeasure (hx e)
  rw [integral_add (integrable_const c)
    ((winIndicator_integrable G x hx S e outside).const_mul a), integral_const_mul,
    winIndicator_integral G x hx S e outside]
  simp

def matchingGenerating (S : Finset G.edgeSet) (c a : ↥S → ℝ)
    (clock : G.edgeSet → ℝ) : ℝ :=
  ∏ i : ↥S, (c i + a i * if i.val ∈ localMinSet G clock then 1 else 0)

theorem measurable_matchingGenerating (S : Finset G.edgeSet) (c a : ↥S → ℝ) :
    Measurable (matchingGenerating G S c a) := by
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.add (measurable_const.mul
    (Measurable.ite (measurable_localMin_mem G i.val).setOf measurable_const measurable_const))

theorem matchingGenerating_integrable (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (c a : ↥S → ℝ) (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 ≤ a i) :
    Integrable (matchingGenerating G S c a) (Measure.pi (fun e => expMeasure (x e))) := by
  let : ∀ e, IsProbabilityMeasure (expMeasure (x e)) := fun e => isProbabilityMeasure_expMeasure (hx e)
  apply (integrable_const (∏ i, (c i + a i))).mono'
    (measurable_matchingGenerating G S c a).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun clock => by
    have hn : ∀ i : ↥S, 0 ≤ c i + a i * (if i.val ∈ localMinSet G clock then 1 else 0) := by
      intro i
      by_cases h : i.val ∈ localMinSet G clock
      · simpa [h] using add_nonneg (hc i) (ha i)
      · simpa [h] using hc i
    unfold matchingGenerating
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => hn i))]
    apply Finset.prod_le_prod₀ (fun i _ => hn i)
    intro i _
    split_ifs <;> simp_all)

theorem matchingGenerating_join (S : Finset G.edgeSet) (hS : IsMatching G S)
    (c a : ↥S → ℝ) (inside : ↥S → ℝ) (outside : {f : G.edgeSet // f ∉ S} → ℝ) :
    matchingGenerating G S c a (joinClock G S inside outside) =
      ∏ i : ↥S, (c i + a i * winIndicator G S i.val outside (inside i)) := by
  unfold matchingGenerating
  apply Finset.prod_congr rfl
  intro i _
  simp only [winIndicator, localMin_join_iff G S hS i.val i.property inside outside]

/-- Integrating the inside clocks factors exactly, because the support is a matching. -/
theorem conditional_expectation_identity (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e)
    (S : Finset G.edgeSet) (hS : IsMatching G S)
    (c a : ↥S → ℝ) (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 ≤ a i) :
    (∫ clock, matchingGenerating G S c a clock ∂Measure.pi (fun e => expMeasure (x e))) =
      ∫ outside, ∏ i : ↥S, (c i + a i * conditionalQ G x S i.val outside)
        ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val)) := by
  let : ∀ e, IsProbabilityMeasure (expMeasure (x e)) := fun e => isProbabilityMeasure_expMeasure (hx e)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : G.edgeSet => ℝ) (fun e => e ∈ S)
  have hp := (measurePreserving_piEquivPiSubtypeProd
    (fun e => expMeasure (x e)) (fun e => e ∈ S)).symm
  have hft : (Subtype.fintype (fun e : G.edgeSet => e ∈ S)) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [hft] at hp
  have hi : Integrable (fun p => matchingGenerating G S c a (split.symm p))
      ((Measure.pi (fun i : ↥S => expMeasure (x i.val))).prod
        (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val)))) :=
    (hp.integrable_comp_emb split.symm.measurableEmbedding).mpr
      (matchingGenerating_integrable G x hx S c a hc ha)
  calc
    _ = ∫ p, matchingGenerating G S c a (split.symm p)
        ∂((Measure.pi (fun i : ↥S => expMeasure (x i.val))).prod
          (Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val)))) :=
      (hp.integral_comp' _).symm
    _ = ∫ outside, ∫ inside, matchingGenerating G S c a (joinClock G S inside outside)
        ∂Measure.pi (fun i : ↥S => expMeasure (x i.val))
        ∂Measure.pi (fun j : {f : G.edgeSet // f ∉ S} => expMeasure (x j.val)) :=
      integral_prod_symm _ hi
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun outside => by
        simp_rw [matchingGenerating_join G S hS c a]
        rw [integral_fintype_prod_eq_prod
          (fun i : ↥S => fun t : ℝ => c i + a i * winIndicator G S i.val outside t)]
        apply Finset.prod_congr rfl
        intro i _
        exact one_clock_factor_integral G x hx S i.val outside (c i) (a i))

end

end UnifiedPSD.LocalClockConditionalExpectation
