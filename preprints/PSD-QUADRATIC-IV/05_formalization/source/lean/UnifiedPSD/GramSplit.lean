import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gram splitting at a cut vertex

Two families on opposite sides of a cut vertex have all cross inner products
zero. Projection of the cut vector onto the span of the left family gives
two orthogonal cut vectors, preserving all corresponding Gram entries and
splitting the diagonal into nonnegative squared-norm budgets.

The left family is finite, so its span is finite-dimensional and complete;
existence of the orthogonal projection is discharged by Mathlib. The ambient
inner product space need not be finite-dimensional or complete. No graph
block-splitting theorem is assumed. This is the analytic one-cut core, not a
formalization of recursive block decomposition of an arbitrary graph.
-/

namespace UnifiedPSD.GramSplit

noncomputable section

variable {ι κ H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def familySpan (U : ι → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range U)

instance familySpan_finiteDimensional (U : ι → H) :
    FiniteDimensional ℝ (familySpan U) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range U)

def cutProjection (U : ι → H) (x : H) : H :=
  (familySpan U).starProjection x

def cutRemainder (U : ι → H) (x : H) : H := x - cutProjection U x

omit [Fintype ι] in
theorem family_mem_span (U : ι → H) (i : ι) : U i ∈ familySpan U :=
  Submodule.subset_span ⟨i, rfl⟩

theorem cutProjection_mem_span (U : ι → H) (x : H) :
    cutProjection U x ∈ familySpan U :=
  Submodule.starProjection_apply_mem (familySpan U) x

omit [Fintype ι] in
/-- Orthogonality to every generator extends to its whole linear span. -/
theorem inner_eq_zero_of_mem_familySpan (U : ι → H) (y : H)
    (hy : ∀ i, inner ℝ (U i) y = 0) {p : H} (hp : p ∈ familySpan U) :
    inner ℝ p y = 0 := by
  change p ∈ Submodule.span ℝ (Set.range U) at hp
  induction hp using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hy i
  | zero => simp
  | add p q _ _ hp hq => simp [inner_add_left, hp, hq]
  | smul a p _ hp => simp [inner_smul_left, hp]

theorem cutProjection_add_cutRemainder (U : ι → H) (x : H) :
    cutProjection U x + cutRemainder U x = x := by
  simp [cutRemainder]

theorem cutRemainder_orthogonal_left (U : ι → H) (x : H) (i : ι) :
    inner ℝ (cutRemainder U x) (U i) = 0 := by
  exact Submodule.starProjection_inner_eq_zero x (U i) (family_mem_span U i)

theorem cutProjection_orthogonal_right (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) (j : κ) :
    inner ℝ (cutProjection U x) (W j) = 0 :=
  inner_eq_zero_of_mem_familySpan U (W j) (fun i => hcross i j)
    (cutProjection_mem_span U x)

theorem cutProjection_orthogonal_cutRemainder (U : ι → H) (x : H) :
    inner ℝ (cutProjection U x) (cutRemainder U x) = 0 := by
  exact Submodule.inner_right_of_mem_orthogonal (cutProjection_mem_span U x)
    (Submodule.sub_starProjection_mem_orthogonal (K := familySpan U) x)

/-- The left piece retains the original cut-to-left Gram entries. -/
theorem cutProjection_inner_left (U : ι → H) (x : H) (i : ι) :
    inner ℝ (cutProjection U x) (U i) = inner ℝ x (U i) := by
  have h := cutRemainder_orthogonal_left U x i
  rw [cutRemainder, inner_sub_left] at h
  linarith

/-- The right piece retains the original cut-to-right Gram entries. -/
theorem cutRemainder_inner_right (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) (j : κ) :
    inner ℝ (cutRemainder U x) (W j) = inner ℝ x (W j) := by
  rw [cutRemainder, inner_sub_left, cutProjection_orthogonal_right U W x hcross j,
    sub_zero]

/-- Exact Pythagorean diagonal splitting, including either zero budget. -/
theorem cut_norm_sq_add (U : ι → H) (x : H) :
    ‖cutProjection U x‖ ^ 2 + ‖cutRemainder U x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (cutProjection U x) (cutRemainder U x)
    (cutProjection_orthogonal_cutRemainder U x)
  rw [cutProjection_add_cutRemainder] at h
  simpa [pow_two] using h.symm

theorem cut_diagonal_budgets (U : ι → H) (x : H) (hx : ‖x‖ = 1) :
    0 ≤ ‖cutProjection U x‖ ^ 2 ∧
    0 ≤ ‖cutRemainder U x‖ ^ 2 ∧
    ‖cutProjection U x‖ ^ 2 + ‖cutRemainder U x‖ ^ 2 = 1 ∧
    ‖cutProjection U x‖ ^ 2 ≤ 1 ∧ ‖cutRemainder U x‖ ^ 2 ≤ 1 := by
  have hp := sq_nonneg ‖cutProjection U x‖
  have hq := sq_nonneg ‖cutRemainder U x‖
  have hs : ‖cutProjection U x‖ ^ 2 + ‖cutRemainder U x‖ ^ 2 = 1 := by
    simpa [hx] using cut_norm_sq_add U x
  exact ⟨hp, hq, hs, by linarith, by linarith⟩

/-- A genuine cut-vertex Gram split: the cross-zero hypothesis is between the
two actual vector families. Projection existence and all preservation and
diagonal identities are proved; no external splitting premise is present. -/
theorem exists_gram_cut_split (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) :
    ∃ p q : H,
      x = p + q ∧ p ∈ familySpan U ∧
      (∀ i, inner ℝ q (U i) = 0) ∧
      (∀ j, inner ℝ p (W j) = 0) ∧
      (∀ i, inner ℝ p (U i) = inner ℝ x (U i)) ∧
      (∀ j, inner ℝ q (W j) = inner ℝ x (W j)) ∧
      inner ℝ p q = 0 ∧ ‖p‖ ^ 2 + ‖q‖ ^ 2 = ‖x‖ ^ 2 := by
  exact ⟨cutProjection U x, cutRemainder U x,
    (cutProjection_add_cutRemainder U x).symm,
    cutProjection_mem_span U x,
    cutRemainder_orthogonal_left U x,
    cutProjection_orthogonal_right U W x hcross,
    cutProjection_inner_left U x,
    cutRemainder_inner_right U W x hcross,
    cutProjection_orthogonal_cutRemainder U x,
    cut_norm_sq_add U x⟩

/-- Unit cut vectors yield two nonnegative diagonal budgets summing exactly
to one while preserving all incident Gram entries on their respective sides. -/
theorem exists_unit_gram_cut_split (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) (hx : ‖x‖ = 1) :
    ∃ p q : H,
      x = p + q ∧
      (∀ i, inner ℝ q (U i) = 0) ∧
      (∀ j, inner ℝ p (W j) = 0) ∧
      (∀ i, inner ℝ p (U i) = inner ℝ x (U i)) ∧
      (∀ j, inner ℝ q (W j) = inner ℝ x (W j)) ∧
      inner ℝ p q = 0 ∧
      0 ≤ ‖p‖ ^ 2 ∧ 0 ≤ ‖q‖ ^ 2 ∧
      ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 ∧ ‖p‖ ^ 2 ≤ 1 ∧ ‖q‖ ^ 2 ≤ 1 := by
  exact ⟨cutProjection U x, cutRemainder U x,
    (cutProjection_add_cutRemainder U x).symm,
    cutRemainder_orthogonal_left U x,
    cutProjection_orthogonal_right U W x hcross,
    cutProjection_inner_left U x,
    cutRemainder_inner_right U W x hcross,
    cutProjection_orthogonal_cutRemainder U x,
    cut_diagonal_budgets U x hx⟩

end

end UnifiedPSD.GramSplit
