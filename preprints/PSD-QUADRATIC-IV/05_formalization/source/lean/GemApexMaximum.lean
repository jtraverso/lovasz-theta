import QuadraticMaximum
import GemEigenScalars

/-! # The actual attained gem apex maximum and its eigenvector identity -/

open scoped BigOperators
open Matrix

namespace UnifiedPSD.GemApexMaximum

open DiagonalCouplingSupport DiagonalCouplingMaximum QuadraticMaximum GemGramScalars

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def projector (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec (fun i => u i) (fun j => u j)

omit [DecidableEq ι] in
theorem projector_hermitian (u : EuclideanSpace ℝ ι) : (projector u).IsHermitian := by
  have h := Matrix.posSemidef_vecMulVec_self_star (fun i => u i)
  simpa [projector] using h.isHermitian

omit [DecidableEq ι] in
theorem inner_coordinates (u : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 v) u = ∑ j, u j * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

omit [DecidableEq ι] in
theorem projector_mulVec (u : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    projector u *ᵥ v = inner ℝ (WithLp.toLp 2 v) u • (fun i => u i) := by
  ext i
  simp only [projector, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, inner_coordinates]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq ι] in
theorem projector_quadratic (u : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    quadratic (projector u) v = (inner ℝ (WithLp.toLp 2 v) u) ^ 2 := by
  unfold quadratic
  rw [projector_mulVec, dotProduct_smul]
  rw [inner_coordinates]
  simp only [smul_eq_mul, dotProduct]
  have hs : (∑ j, v j * u j) = ∑ j, u j * v j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

def operator (X Y Z W : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  projector Y + projector Z - projector X - projector W

omit [DecidableEq ι] in
theorem operator_hermitian (X Y Z W : EuclideanSpace ℝ ι) :
    (operator X Y Z W).IsHermitian :=
  (((projector_hermitian Y).add (projector_hermitian Z)).sub
    (projector_hermitian X)).sub (projector_hermitian W)

omit [DecidableEq ι] in
theorem operator_quadratic (X Y Z W : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    quadratic (operator X Y Z W) v = apexValue X Y Z W (WithLp.toLp 2 v) := by
  unfold operator quadratic
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
  change quadratic (projector Y) v + quadratic (projector Z) v -
    quadratic (projector X) v - quadratic (projector W) v = _
  rw [projector_quadratic, projector_quadratic, projector_quadratic, projector_quadratic]
  rfl

omit [DecidableEq ι] in
theorem operator_action (X Y Z W : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    WithLp.toLp 2 (operator X Y Z W *ᵥ v) =
      inner ℝ (WithLp.toLp 2 v) Y • Y + inner ℝ (WithLp.toLp 2 v) Z • Z -
        inner ℝ (WithLp.toLp 2 v) X • X - inner ℝ (WithLp.toLp 2 v) W • W := by
  ext i
  simp [operator, Matrix.sub_mulVec, Matrix.add_mulVec, projector_mulVec]

/-- The eigenvector and homogeneous Rayleigh bound are constructed from
compactness on the unit sphere; they are not hypotheses on the path. -/
theorem exists_apex_maximum [Nonempty ι] (X Y Z W : EuclideanSpace ℝ ι) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧
      (∀ q : EuclideanSpace ℝ ι,
        apexValue X Y Z W q ≤ apexValue X Y Z W v * ‖q‖ ^ 2) ∧
      apexValue X Y Z W v • v =
        inner ℝ v Y • Y + inner ℝ v Z • Z - inner ℝ v X • X - inner ℝ v W • W := by
  obtain ⟨v, hv, hm, he⟩ := QuadraticMaximum.exists_maximum
    (operator X Y Z W) (operator_hermitian X Y Z W)
  refine ⟨WithLp.toLp 2 v, (normSq_one_iff_euclidean_unit v).mp hv, ?_, ?_⟩
  · intro q
    have h := hm (fun i => q i)
    rw [operator_quadratic, operator_quadratic, normSq_eq_euclidean_norm_sq] at h
    exact h
  · have h := congrArg (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) he
    rw [operator_action, operator_quadratic] at h
    exact h.symm

end

end UnifiedPSD.GemApexMaximum
