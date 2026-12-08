module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic

@[expose] public section

/-! A generic supporting functional with strictly positive objective coefficient.
The hypotheses isolate the geometric work (full-dimensional hypograph and local
two-sided feasibility) from the Hahn–Banach step. -/

noncomputable section

open Set

namespace ThetaSDP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Decompose a continuous linear functional on a product. -/
theorem functional_split (f : StrongDual ℝ (E × ℝ)) (x : E) (t : ℝ) :
    f (x,t) = f (x,0) + t * f (0,1) := by
  have heq : (x,t) = (x,(0 : ℝ)) + t • ((0 : E),(1 : ℝ)) := by
    ext <;> simp
  calc
    f (x,t) = f ((x,(0 : ℝ)) + t • ((0 : E),(1 : ℝ))) := congrArg f heq
    _ = _ := by rw [map_add, map_smul]; rfl

theorem support_positive_objective {S : Set (E × ℝ)} {p : ℝ}
    (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hboundary : (0, p) ∉ interior S)
    (hdown : (0, p - 1) ∈ S)
    (hproj : ∀ x : E, ∃ a : ℝ, 0 < a ∧ (a • x, 0) ∈ S) :
    ∃ f : StrongDual ℝ (E × ℝ), 0 < f (0, 1) ∧ ∀ z ∈ S, f z ≤ f (0, p) := by
  obtain ⟨f, hfne, hf⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hconv hboundary hint
  let b := f (0, 1)
  have hsplit (x : E) (t : ℝ) : f (x, t) = f (x, 0) + t * b :=
    functional_split f x t
  have horigin : f (0, (0 : ℝ)) = 0 := by
    change f 0 = 0
    exact map_zero f
  have hval (t : ℝ) : f (0, t) = t * b := by rw [hsplit, horigin, zero_add]
  have hb : 0 ≤ b := by
    have h := hf (0, p - 1) hdown
    rw [hval, hval] at h
    linarith
  have hbpos : 0 < b := by
    by_contra! hn
    have hb0 : b = 0 := le_antisymm hn hb
    have hnonpos (x : E) : f (x, 0) ≤ 0 := by
      obtain ⟨a, ha, hx⟩ := hproj x
      have h := hf (a • x, 0) hx
      rw [hval, hb0, mul_zero] at h
      have heq : (a • x, (0 : ℝ)) = a • (x, (0 : ℝ)) := by ext <;> simp
      rw [heq, map_smul, smul_eq_mul] at h
      by_contra! hh
      exact (not_lt_of_ge h) (mul_pos ha hh)
    have hzero (x : E) : f (x, 0) = 0 := by
      have hn' := hnonpos (-x)
      have hneg : f (-x, (0 : ℝ)) = -f (x, 0) := by
        simpa using map_neg f (x, (0 : ℝ))
      rw [hneg] at hn'
      linarith [hnonpos x]
    apply hfne
    apply ContinuousLinearMap.ext
    rintro ⟨x,t⟩
    change f (x,t) = 0
    rw [hsplit, hzero, hb0, mul_zero, add_zero]
  exact ⟨f, hbpos, hf⟩

end ThetaSDP
