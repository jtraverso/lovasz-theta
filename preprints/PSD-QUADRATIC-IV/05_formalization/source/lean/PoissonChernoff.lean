import RankTwoHomogeneous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Poisson transform and Chernoff tails for the actual finite law

The marginal vector is heterogeneous. No independence of edge indicators is
assumed: the only probabilistic hypothesis is the law's Poisson comparison.
-/

open scoped BigOperators

namespace UnifiedPSD.PoissonChernoff

open PoissonRankTwo

noncomputable section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def score (states : Ω → Finset E) (c : E → ℝ) (ω : Ω) : ℝ :=
  ∑ e ∈ states ω, c e

def mean (z c : E → ℝ) : ℝ := ∑ e, z e * c e

def tailMass (states : Ω → Finset E) (w : Ω → ℝ) (c : E → ℝ) (b : ℝ) : ℝ :=
  ∑ ω, if b ≤ score states c ω then w ω else 0

theorem score_expectation (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z) :
    (∑ ω, law.weight ω * score states c ω) = mean z c :=
  RankTwoHomogeneous.expected_sum states z law c

theorem joint_exponential_bound (states : Ω → Finset E) (z h : E → ℝ)
    (law : FinitePoissonLaw states z) (hh : ∀ e, 0 ≤ h e) :
    (∑ ω, law.weight ω * Real.exp (score states h ω)) ≤
      Real.exp (∑ e, z e * (Real.exp (h e) - 1)) := by
  have hp := law.poisson (fun e => Real.exp (h e) - 1)
    (fun e => sub_nonneg.mpr (Real.one_le_exp (hh e)))
  convert hp using 1
  apply Finset.sum_congr rfl
  intro ω _
  congr 1
  simp only [score, Real.exp_sum, add_sub_cancel]

/-- Equation (4.16), including λ=0 and zero edge weights. -/
theorem weighted_exponential_bound (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z)
    (hc₀ : ∀ e, 0 ≤ c e) (hc₁ : ∀ e, c e ≤ 1) (l : ℝ) (hl : 0 ≤ l) :
    (∑ ω, law.weight ω * Real.exp (l * score states c ω)) ≤
      Real.exp ((Real.exp l - 1) * mean z c) := by
  have hedge (e : E) : Real.exp (l * c e) - 1 ≤ c e * (Real.exp l - 1) := by
    have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ l)
      (sub_nonneg.mpr (hc₁ e)) (hc₀ e) (show (1 - c e) + c e = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hh
    rw [mul_comm l]
    linarith
  have hbase := joint_exponential_bound states z (fun e => l * c e) law
    (fun e => mul_nonneg hl (hc₀ e))
  have hscore : ∀ ω, score states (fun e => l * c e) ω = l * score states c ω := by
    intro ω
    simp [score, Finset.mul_sum]
  simp_rw [hscore] at hbase
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  calc
    (∑ e, z e * (Real.exp (l * c e) - 1)) ≤
        ∑ e, z e * (c e * (Real.exp l - 1)) := Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_left (hedge e)
        (GeneralPairCapacity.finiteLaw_marginal_nonneg states z law e))
    _ = (Real.exp l - 1) * mean z c := by
      simp only [mean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem exponential_markov (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z) (b l : ℝ) (hl : 0 ≤ l) :
    tailMass states law.weight c b * Real.exp (l * b) ≤
      ∑ ω, law.weight ω * Real.exp (l * score states c ω) := by
  unfold tailMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hb : b ≤ score states c ω
  · simp only [ite_eq_left hb]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hl)) (law.nonneg ω)
  · simp only [ite_eq_right hb, zero_mul]
    exact mul_nonneg (law.nonneg ω) (Real.exp_nonneg _)

theorem upper_tail_exp (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z)
    (hc₀ : ∀ e, 0 ≤ c e) (hc₁ : ∀ e, c e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    tailMass states law.weight c ((1 + δ) * mean z c) ≤
      Real.exp (mean z c * (δ - (1 + δ) * Real.log (1 + δ))) := by
  have hpos : 0 < 1 + δ := by linarith
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hm := (exponential_markov states z c law ((1 + δ) * mean z c)
    (Real.log (1 + δ)) hl).trans
      (weighted_exponential_bound states z c law hc₀ hc₁ (Real.log (1 + δ)) hl)
  have hd := (le_div_iff₀ (Real.exp_pos _)).mpr hm
  rw [← Real.exp_sub, Real.exp_log hpos] at hd
  convert hd using 1
  congr 1
  ring

/-- Corollary 4.10, in the exact printed power form. In fact the proof also
covers mean zero without needing division by the mean. -/
theorem upper_tail_chernoff (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z)
    (hc₀ : ∀ e, 0 ≤ c e) (hc₁ : ∀ e, c e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    tailMass states law.weight c ((1 + δ) * mean z c) ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ mean z c := by
  have hpos : 0 < 1 + δ := by linarith
  have hrpow : 0 < (1 + δ) ^ (1 + δ) := Real.rpow_pos_of_pos hpos _
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos δ) hrpow),
    Real.log_div (Real.exp_ne_zero _) (ne_of_gt hrpow), Real.log_exp,
    Real.log_rpow hpos]
  simpa only [mul_comm] using upper_tail_exp states z c law hc₀ hc₁ δ hδ

/-- A zero mean forces a zero score at every state carrying positive mass. -/
theorem zero_mean_score (states : Ω → Finset E) (z c : E → ℝ)
    (law : FinitePoissonLaw states z) (hc₀ : ∀ e, 0 ≤ c e)
    (hm : mean z c = 0) (ω : Ω) (hω : 0 < law.weight ω) :
    score states c ω = 0 := by
  have hs (ω : Ω) : 0 ≤ score states c ω :=
    Finset.sum_nonneg (fun e _ => hc₀ e)
  have hsum := score_expectation states z c law
  rw [hm] at hsum
  have ht : law.weight ω * score states c ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (law.nonneg w) (hs w))).mp
      hsum ω (Finset.mem_univ _)
  exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt hω)

end

end UnifiedPSD.PoissonChernoff
