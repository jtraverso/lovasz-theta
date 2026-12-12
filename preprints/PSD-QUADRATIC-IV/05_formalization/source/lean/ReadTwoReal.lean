import ReadTwoHolder

/-! # Real-valued read-two Hölder and the Poisson factor estimate -/

open scoped BigOperators ENNReal
open MeasureTheory

namespace UnifiedPSD.ReadTwoReal

open ReadTwoHolder

noncomputable section

theorem read_two_real {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : I → (J → ℝ) → ℝ) (hf : ∀ i, Measurable (f i))
    (hnonneg : ∀ i x, 0 ≤ f i x)
    (hL2 : ∀ i, Integrable (fun x => f i x ^ (2 : ℕ)) (Measure.pi μ))
    (S : I → Finset J)
    (hdep : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ 2) :
    (∫ x, ∏ i, f i x ∂Measure.pi μ) ≤
      ∏ i, Real.sqrt (∫ x, f i x ^ (2 : ℕ) ∂Measure.pi μ) := by
  let g : I → (J → ℝ) → ℝ≥0∞ := fun i x => ENNReal.ofReal (f i x)
  have hg : ∀ i, Measurable (g i) := fun i => (hf i).ennreal_ofReal
  have hdepG : ∀ i x y, (∀ j ∈ S i, x j = y j) → g i x = g i y := by
    intro i x y hh
    exact congrArg ENNReal.ofReal (hdep i x y hh)
  have hh := read_two μ g hg S hdepG hread
  have hsq (i : I) : (∫⁻ x, g i x ^ (2 : ℕ) ∂Measure.pi μ) =
      ENNReal.ofReal (∫ x, f i x ^ (2 : ℕ) ∂Measure.pi μ) := by
    have he := (ofReal_integral_eq_lintegral_ofReal (hL2 i)
      (Filter.Eventually.of_forall (fun x => sq_nonneg (f i x)))).symm
    simpa only [g, ENNReal.ofReal_pow (hnonneg i _)] using he
  have hfin : (∏ i, L2 (Measure.pi μ) (g i)) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro i _
    unfold L2
    rw [hsq]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hh
  have hleft : (∫⁻ x, ∏ i, g i x ∂Measure.pi μ).toReal =
      ∫ x, ∏ i, f i x ∂Measure.pi μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hnonneg i x)))
      (Finset.measurable_prod _ (fun i _ => hf i)).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg i x)).symm
  have hright : (∏ i, L2 (Measure.pi μ) (g i)).toReal =
      ∏ i, Real.sqrt (∫ x, f i x ^ (2 : ℕ) ∂Measure.pi μ) := by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    unfold L2
    rw [hsq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
      (integral_nonneg (fun x => sq_nonneg (f i x))), Real.sqrt_eq_rpow]
  rwa [hleft, hright] at hreal

end

end UnifiedPSD.ReadTwoReal
