import UnifiedPSD.PoissonRankTwo
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! # Finite matching laws obtained from a measured random construction -/

open scoped BigOperators
open MeasureTheory

namespace UnifiedPSD.FiniteProbabilityPushforward

noncomputable section

variable {X Ω E : Type*} [MeasurableSpace X] [Fintype Ω] [DecidableEq Ω]
  [Fintype E] [DecidableEq E]

def weight (μ : Measure X) (f : X → Ω) (ω : Ω) : ℝ := μ.real (f ⁻¹' {ω})

omit [Fintype Ω] [DecidableEq Ω] in
theorem weight_nonneg (μ : Measure X) (f : X → Ω) (ω : Ω) : 0 ≤ weight μ f ω :=
  measureReal_nonneg

omit [DecidableEq Ω] in
theorem weight_sum (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Ω)
    (hf : ∀ ω, MeasurableSet (f ⁻¹' {ω})) : ∑ ω, weight μ f ω = 1 := by
  have hh := sum_measureReal_preimage_singleton (μ := μ) Finset.univ (fun ω _ => hf ω)
  simpa only [weight, Finset.coe_univ, Set.preimage_univ, probReal_univ] using hh

omit [DecidableEq Ω] in
/-- The finite pushforward preserves the expectation of every observable. -/
theorem expectation_eq (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Ω)
    (hf : ∀ ω, MeasurableSet (f ⁻¹' {ω})) (g : Ω → ℝ) :
    (∑ ω, weight μ f ω * g ω) = ∫ x, g (f x) ∂μ := by
  have he : (fun x => g (f x)) =
      fun x => ∑ ω, (f ⁻¹' {ω}).indicator (fun _ => g ω) x := by
    funext x
    symm
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro ω _ hω
      have hfx : f x ≠ ω := Ne.symm hω
      simp [hfx]
    · simp
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro ω _
    rw [integral_indicator_const (g ω) (hf ω)]
    rfl
  · intro ω _
    exact (integrable_const (g ω)).indicator (hf ω)

omit [DecidableEq Ω] [Fintype E] in
theorem marginal_eq (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Ω)
    (hf : ∀ ω, MeasurableSet (f ⁻¹' {ω})) (states : Ω → Finset E) (e : E) :
    (∑ ω, if e ∈ states ω then weight μ f ω else 0) =
      μ.real {x | e ∈ states (f x)} := by
  have hh := sum_measureReal_preimage_singleton (μ := μ)
    (Finset.univ.filter (fun ω => e ∈ states ω)) (fun ω _ => hf ω)
  simpa [weight, Finset.sum_filter] using hh

/-- A measurable random matching construction gives a finite law with the
same marginals and generating function. -/
def finitePoissonLaw (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Ω)
    (hf : ∀ ω, MeasurableSet (f ⁻¹' {ω})) (states : Ω → Finset E) (z : E → ℝ)
    (hmarginal : ∀ e, μ.real {x | e ∈ states (f x)} = z e)
    (hpoisson : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∫ x, ∏ e ∈ states (f x), (1 + a e) ∂μ) ≤ Real.exp (∑ e, z e * a e)) :
    PoissonRankTwo.FinitePoissonLaw states z where
  weight := weight μ f
  nonneg := weight_nonneg μ f
  normalized := weight_sum μ f hf
  marginal e := (marginal_eq μ f hf states e).trans (hmarginal e)
  poisson a ha := by
    rw [expectation_eq μ f hf]
    exact hpoisson a ha

end

end UnifiedPSD.FiniteProbabilityPushforward
