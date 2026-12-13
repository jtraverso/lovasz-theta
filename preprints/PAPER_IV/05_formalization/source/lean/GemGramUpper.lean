import GemApexMaximum
import GemRootMaximum

/-! # The gem upper bound from an arbitrary supported Gram realization -/

namespace UnifiedPSD.GemGramUpper

open GemGramScalars GemEigenScalars GemApexMaximum GemAlgebra GemPolynomial
  GemPositiveRoot GemRootMaximum

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def score (X Y Z W v : EuclideanSpace ℝ ι) : ℝ :=
  (inner ℝ X Y) ^ 2 + (inner ℝ Z W) ^ 2 - (inner ℝ Y Z) ^ 2 + apexValue X Y Z W v

/-- The complete spectral and scalar reduction is proved from the five
vectors. There are no externally supplied eigenvalues, Schur constraints,
or scalar extremality assumptions. -/
theorem score_le_root (X Y Z W u : EuclideanSpace ℝ ι)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1) (hW : ‖W‖ = 1)
    (hu : ‖u‖ = 1)
    (hXZ : inner ℝ X Z = 0) (hXW : inner ℝ X W = 0) (hYW : inner ℝ Y W = 0)
    (r : ℝ) (hr : 0 ≤ r) (hp : gemP r = 0) :
    score X Y Z W u ≤ gemH r := by
  obtain ⟨v, hv, hm, he⟩ := exists_apex_maximum X Y Z W
  let μ := apexValue X Y Z W v
  have hμbound : apexValue X Y Z W u ≤ μ := by simpa [hu] using hm u
  by_cases hμ : 0 < μ
  · have hs := scalar_upper_bound X Y Z W v hX hY hZ hW hv hXZ hXW hYW μ hμ he hm
    have hroot := root_global_maximum r μ hr hp hμ.le
    unfold score
    linarith
  · have hμ0 : μ ≤ 0 := le_of_not_gt hμ
    have hXY := defect_nonneg X Y hX hY
    have hZW := defect_nonneg Z W hZ hW
    have hroot := (gemP_nonneg_root_value_bracket r hr hp).1
    dsimp [defect] at hXY hZW
    unfold score
    nlinarith [sq_nonneg (inner ℝ Y Z)]

end

end UnifiedPSD.GemGramUpper
