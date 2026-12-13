import WidthTwoScalar
import GraphC4

/-! # The square budget inequality from the actual square's retention factor

A planar Gram rotation dominates every four-coordinate budget vector.
Consequently the square input for width-two reduction follows from κ(C₄),
without assuming the explicit scalar formula for that constant.
-/

open scoped BigOperators

namespace UnifiedPSD.SquareBudgetFromKappa

open GraphAllocation GraphPoweredRetention GraphReciprocal GraphC4
open PoissonRankTwo C4Gram WidthTwoScalar

noncomputable section

theorem budgets_law_of_le_kappa (z : Fin 4 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 ≤ p)
    (ht : t ≤ kappa square (2 * p)) :
    Nonempty (FinitePoissonLaw c4State (fun i => t * z i ^ p)) := by
  let u := max (z 0) (z 2)
  let v := max (z 1) (z 3)
  have hu : 0 ≤ u := (hz 0).trans (le_max_left _ _)
  have hv : 0 ≤ v := (hz 1).trans (le_max_left _ _)
  have huv : u + v ≤ 1 := opposite_maxima_sum_le_one z h01 h12 h23 h30
  have hv1 : v ≤ 1 := by linarith
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hf : ‖f‖ = 1 := by simp [f]
  have hef : inner ℝ e f = 0 := by simp [e, f, EuclideanSpace.inner_single_left]
  let U := c4Rotation e f (Real.sqrt (1 - v)) (Real.sqrt v)
  have hc : (Real.sqrt (1 - v)) ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
  have hs : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv
  have hnorm := c4Rotation_unit e f (Real.sqrt (1 - v)) (Real.sqrt v) he hf hef (by rw [hc, hs]; ring)
  have hnon := c4Rotation_nonedges e f (Real.sqrt (1 - v)) (Real.sqrt v) he hf hef
  have hR := gram_supported U hnorm hnon.1 hnon.2
  have hsq : c4GramSquares U = c4Alternating (1 - v) v := by
    simpa only [hc, hs] using c4Rotation_squares e f (Real.sqrt (1 - v)) (Real.sqrt v) he hf hef
  have hret := (le_kappa_iff square (2 * p) t ht0 ht1).mp ht (Matrix.gram ℝ U) hR
  have hpow (i : Fin 4) : poweredEdge square (Matrix.gram ℝ U) (2 * p) (edgeLabel i) =
      c4Alternating (1 - v) v i ^ p := by
    have hm : poweredEdge square (Matrix.gram ℝ U) (2 * p) (edgeLabel i) =
        (poweredEdge square (Matrix.gram ℝ U) 2 (edgeLabel i)) ^ p :=
      Real.rpow_mul (abs_nonneg _) 2 p
    rw [hm, poweredEdge_two_gram U hR, hsq]
  have heq : (fun a => t * poweredEdge square (Matrix.gram ℝ U) (2 * p) a) =
      fun a => t * c4Alternating (1 - v) v (edgeEquiv.symm a) ^ p := by
    funext a
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective a
    rw [Equiv.symm_apply_apply]
    exact congrArg (t * ·) (hpow i)
  rw [heq] at hret
  have hlaw := (poisson_iff_seven (fun i => t * c4Alternating (1 - v) v i ^ p)).mp hret
  apply c4_poisson_downward _ _ hlaw
  · intro i
    exact mul_nonneg ht0 (Real.rpow_nonneg (hz i) p)
  · intro i
    apply mul_le_mul_of_nonneg_left _ ht0
    apply Real.rpow_le_rpow (hz i) _ hp
    fin_cases i <;> simp only [c4Alternating]
    · change z 0 ≤ 1 - v
      have hi : z 0 ≤ u := le_max_left _ _
      linarith
    · exact le_max_left _ _
    · change z 2 ≤ 1 - v
      have hi : z 2 ≤ u := le_max_right _ _
      linarith
    · exact le_max_right _ _

/-- The four-coordinate inequality is a consequence of the graph's κ. -/
theorem squareBudgetBound_of_le_kappa (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : 0 ≤ p) (ht : t ≤ kappa square (2 * p)) : SquareBudgetBound t p := by
  intro x₀ x₁ y₀ y₁ hx₀ hx₁ hy₀ hy₁ hx hy hcol₀ hcol₁
  let z : Fin 4 → ℝ := ![x₀, y₀, y₁, x₁]
  obtain ⟨law⟩ := budgets_law_of_le_kappa z (by intro i; fin_cases i <;> assumption)
    hcol₀ hy (by change y₁ + x₁ ≤ 1; linarith) (by change x₁ + x₀ ≤ 1; linarith) t p ht0 ht1 hp ht
  have h := c4_capacity_of_poisson (fun i => t * z i ^ p) law
  change t * x₀ ^ p + t * y₀ ^ p + t * y₁ ^ p + t * x₁ ^ p - 1 ≤
    pairCapacity (t * x₀ ^ p) (t * y₁ ^ p) + pairCapacity (t * y₀ ^ p) (t * x₁ ^ p) at h
  have h1 := pairCapacity_le_quadratic (t * x₀ ^ p) (t * y₁ ^ p)
  have h2 := pairCapacity_le_quadratic (t * y₀ ^ p) (t * x₁ ^ p)
  unfold squareSlack
  nlinarith

end

end UnifiedPSD.SquareBudgetFromKappa
