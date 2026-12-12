import ExpPolynomialTangency
import GraphEvenClique
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Algebraic obstruction at a positive contact of the general Poisson profile

This module proves the transcendence implication for every rank. Existence
of the positive contact for the optimal mass is a separate analytic input.
-/

open scoped BigOperators

namespace UnifiedPSD.GeneralMassTranscendence

open Polynomial ExpPolynomialTangency PoissonRoute GraphEvenClique

noncomputable section

def layerPolynomial (s : ℕ) (m : RealAlgebraic) : Polynomial RealAlgebraic :=
  ∑ j ∈ Finset.range (s + 1),
    C ((s.choose j : RealAlgebraic) * (1 - (j : RealAlgebraic) * ((s : RealAlgebraic) - m) / s) /
      ∏ i ∈ Finset.range j, (((2 * s - 1 - 2 * i).choose 1 : ℕ) : RealAlgebraic)) * X ^ j

theorem layerPolynomial_eval (s : ℕ) (m : RealAlgebraic) (t : ℝ) :
    (layerPolynomial s m).eval₂ (algebraMap RealAlgebraic ℝ) t = generalLayerRay s (m : ℝ) t := by
  unfold layerPolynomial generalLayerRay
  rw [Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [blockProfile]
  ring

/-- The exact positive stationary contact forces the expected matching mass
to be transcendental; no finite-rank case split is used. -/
theorem mass_transcendental_of_contact (s : ℕ) (hs : 2 ≤ s)
    (m t : ℝ) (hm : 0 < m) (ht : 0 < t)
    (hv : generalLayerRay s m t = Real.exp (m / (2 * s - 1) * t))
    (hd : HasDerivAt (generalLayerRay s m)
      (m / (2 * s - 1) * Real.exp (m / (2 * s - 1) * t)) t) :
    Transcendental ℚ m := by
  intro hma
  let b : RealAlgebraic := ⟨m, mem_algebraicClosure_iff.mpr hma⟩
  let a : RealAlgebraic := b / (2 * (s : RealAlgebraic) - 1)
  let P := layerPolynomial s b
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : (2 * (s : ℝ) - 1) ≠ 0 := by linarith
  have hae : (a : ℝ) = m / (2 * s - 1) := by
    change (algebraMap RealAlgebraic ℝ) (b / (2 * (s : RealAlgebraic) - 1)) = _
    rw [map_div₀, map_sub, map_mul, map_ofNat, map_natCast, map_one]
    rfl
  have ha : a ≠ 0 := by
    intro h
    have hh := congrArg (fun z : RealAlgebraic => (z : ℝ)) h
    rw [hae] at hh
    exact (div_ne_zero hm.ne' hden) hh
  have hvalue : P.eval₂ (algebraMap RealAlgebraic ℝ) t = Real.exp ((a : ℝ) * t) := by
    rw [hae]
    exact (layerPolynomial_eval s b t).trans hv
  have hf : (fun x : ℝ => (P.map (algebraMap RealAlgebraic ℝ)).eval x) = generalLayerRay s m := by
    funext x
    simpa only [eval_map] using layerPolynomial_eval s b x
  have hpoly := (P.map (algebraMap RealAlgebraic ℝ)).hasDerivAt t
  rw [hf] at hpoly
  have hder : P.derivative.eval₂ (algebraMap RealAlgebraic ℝ) t =
      (a : ℝ) * Real.exp ((a : ℝ) * t) := by
    rw [hae]
    have hh := hpoly.unique hd
    simpa only [derivative_map, eval_map] using hh
  exact no_nonzero_tangency P a ha t ht.ne' hvalue hder

end

end UnifiedPSD.GeneralMassTranscendence
