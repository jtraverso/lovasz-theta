import RationalComputedCompactLaw
import ComputableSharpBlockFactor

/-! # Graph-to-table entry point at the sharp exponent-two factors

The program receives adjacency and rational matrix entries. It computes
both the canonical-block decomposition and the exact sharp rational
factors. Block models appear only as the theorem's class hypothesis.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedSharpLaw

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem
  RationalRankTwoRecipe RationalCompactAssembly RationalComputedCompactTables
  RationalEffectiveCut PoissonRankTwo MatchingGenerating MatchingHomogeneous RankTwoHomogeneous

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def compute (Q : Matrix V V ℚ) : Option (Tables G) :=
  RationalComputedCompactTables.compute G (ComputableSharpBlockFactor.blockFactor G) Q

/-- Every coefficient in this compact law is the output of the numerical
program. No block model, real PSD matrix, square root, maximum-flow oracle,
or table of global matchings is an input to `compute`. -/
theorem compute_correct (models : Models G) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (realMatrix Q)) :
    ∃ tab : Tables G, compute G Q = some tab ∧
      (∀ v c, 0 ≤ tab.p v c) ∧ (∀ v, ∑ c, tab.p v c = 1) ∧
      (∀ B s, 0 ≤ tab.w B s) ∧ (∀ B, ∑ s, tab.w B s = 1) ∧
      ∃ law : FinitePoissonLaw (outputState G) (sharpMarginal G models (realMatrix Q)),
        (∀ ω, law.weight ω =
          (((∏ v, tab.p v (ω.1 v)) * (∏ B, tab.w B (ω.2 B)) : ℚ) : ℝ)) ∧
        (∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
          homogeneous (outputState G) law.weight a k ≤
            (∑ e, sharpMarginal G models (realMatrix Q) e * a e) ^ k /
              (k.factorial : ℝ)) := by
  apply RationalComputedCompactLaw.compute_correct G
    (ComputableSharpBlockFactor.blockFactor G) models
  · intro B
    apply Rat.cast_injective (α := ℝ)
    exact (ComputableSharpBlockFactor.blockFactor_model G B.val (models B)).trans
      (factorTwo_cast (models B)).symm
  · exact hQ

end UnifiedPSD.RationalComputedSharpLaw
