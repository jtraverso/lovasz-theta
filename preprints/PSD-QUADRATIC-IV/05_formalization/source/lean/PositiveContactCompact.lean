import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! Compactness and uniform second-derivative lemmas for positive contacts. -/

namespace UnifiedPSD.PositiveContactCompact

open Set Filter

/-- Strict positive curvature at a shared double zero gives a uniform
nonnegative interval for all nearby parameters on the right. -/
theorem uniform_small_nonneg (F F₁ F₂ : ℝ → ℝ → ℝ) (θ : ℝ)
    (hzero : ∀ m, F m 0 = 0) (hzero₁ : ∀ m, F₁ m 0 = 0)
    (hder : ∀ m t, HasDerivAt (F m) (F₁ m t) t)
    (hder₁ : ∀ m t, HasDerivAt (F₁ m) (F₂ m t) t)
    (hcont₂ : Continuous (fun p : ℝ × ℝ => F₂ p.1 p.2)) (hpos : 0 < F₂ θ 0) :
    ∃ b δ : ℝ, θ < b ∧ 0 < δ ∧
      ∀ m ∈ Icc θ b, ∀ t ∈ Icc 0 δ, 0 ≤ F m t := by
  have hca : ContinuousAt (fun p : ℝ × ℝ => F₂ p.1 p.2) (θ, 0) := hcont₂.continuousAt
  have hev := hca.eventually (lt_mem_nhds hpos)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp hev
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcurv : ∀ m ∈ Icc θ (θ + δ), ∀ t ∈ Icc 0 δ, 0 ≤ F₂ m t := by
    intro m hm t ht
    apply (hh (show dist (m, t) (θ, 0) < ε from ?_)).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hm.1), abs_of_nonneg ht.1]
    apply max_lt <;> dsimp [δ] at * <;> linarith [hm.2, ht.2]
  refine ⟨θ + δ, δ, by linarith, hδ, ?_⟩
  intro m hm t ht
  have hm₁ : MonotoneOn (F₁ m) (Icc 0 δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun x _ => (hder₁ m x).continuousAt.continuousWithinAt)
      (fun x _ => (hder₁ m x).hasDerivWithinAt)
      (fun x hx => hcurv m hm x (interior_subset hx))
  have hF₁ : ∀ x ∈ Icc 0 δ, 0 ≤ F₁ m x := by
    intro x hx
    have h := hm₁ (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩) hx hx.1
    rwa [hzero₁] at h
  have hm₀ : MonotoneOn (F m) (Icc 0 δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun x _ => (hder m x).continuousAt.continuousWithinAt)
      (fun x _ => (hder m x).hasDerivWithinAt)
      (fun x hx => hF₁ x (interior_subset hx))
  have h := hm₀ (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩) ht ht.1
  rwa [hzero] at h

/-- If every parameter above the optimum has an obstruction in one fixed
compact positive interval, the optimum itself has a positive contact. -/
theorem contact_of_bounded_obstructions (F : ℝ → ℝ → ℝ) (θ b δ T : ℝ)
    (hθb : θ < b) (hδ : 0 < δ)
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hgood : ∀ t, 0 ≤ t → 0 ≤ F θ t)
    (hbad : ∀ m ∈ Ioc θ b, ∃ t ∈ Icc δ T, F m t < 0) :
    ∃ t ∈ Icc δ T, 0 < t ∧ F θ t = 0 := by
  let S : Set (ℝ × ℝ) := (Icc θ b ×ˢ Icc δ T) ∩ {p | F p.1 p.2 ≤ 0}
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le hcont continuous_const)
  have incl : Ioc θ b ⊆ Prod.fst '' S := by
    intro m hm
    obtain ⟨t, ht, hf⟩ := hbad m hm
    exact ⟨(m, t), ⟨⟨⟨hm.1.le, hm.2⟩, ht⟩, hf.le⟩, rfl⟩
  have hcl := closure_minimal incl (hc.image continuous_fst).isClosed
  rw [closure_Ioc hθb.ne] at hcl
  obtain ⟨⟨m, t⟩, ⟨⟨_, ht⟩, hf⟩, hm⟩ := hcl (left_mem_Icc.mpr hθb.le)
  change m = θ at hm
  subst m
  have htp : 0 < t := hδ.trans_le ht.1
  exact ⟨t, ht, htp, le_antisymm hf (hgood t htp.le)⟩

end UnifiedPSD.PositiveContactCompact
