import RationalCompactAssembly

/-! # The literal finite rational description in Corollary 5.3

The data are one rational number per categorical/table index, not a table
of all global matchings. All laws below are certified consequences of
those data. The size bound counts parameters, not their binary lengths or
the running time needed to find them.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalCompactDescription

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem GraphPairCapacity
  GraphPoissonAllocation RationalMatrixEntries RationalCompactSamples
  RationalRankTwoRecipe RationalCompactAssembly PoissonRankTwo MatchingGenerating
  RankTwoHomogeneous

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A rational parameter array plus proof of its meaning. The certificate is
in `Prop`: the actual numerical data consist only of the parameter array. -/
structure IsDescription (models : Models G) (M : Matrix V V ℝ)
    (q : ParameterIndex G → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  category_normalized : ∀ v, ∑ c, q (.inl (v, c)) = 1
  sample_normalized : ∀ B, ∑ s, q (.inr (B, s)) = 1
  realizes : ∃ law : FinitePoissonLaw (outputState G) (sharpMarginal G models M),
    (∀ ω, law.weight ω =
      (((∏ v, q (.inl (v, ω.1 v))) *
        (∏ B, q (.inr (B, ω.2 B))) : ℚ) : ℝ)) ∧
    (∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
      homogeneous (outputState G) law.weight a k ≤
        (∑ e, sharpMarginal G models M e * a e) ^ k / (k.factorial : ℝ))

/-- Arbitrary rational supported input, including zero diagonal block
budgets, gives one rational product description with polynomially many
parameters and one law satisfying every product and homogeneous test. -/
theorem exists_description (models : Models G) (M : Matrix V V ℝ)
    (hM : SupportedCorrelation G M) (hQ : RationalEntries M) :
    ∃ q : ParameterIndex G → ℚ,
      IsDescription G models M q ∧
      Fintype.card (ParameterIndex G) ≤
        Fintype.card V * (Fintype.card G.edgeSet + 1) +
          Fintype.card G.edgeSet *
            ((Fintype.card G.edgeSet) ^ 2 + 2 * Fintype.card G.edgeSet) := by
  obtain ⟨p, w, hp0, hp1, hw0, hw1, law, hweight, hhom⟩ :=
    exists_compact_rational_law G models M hM hQ
  let q : ParameterIndex G → ℚ
    | .inl (v, c) => p v c
    | .inr (B, s) => w B s
  refine ⟨q, ?_, parameterIndex_card_le G⟩
  refine ⟨?_, hp1, hw1, law, hweight, hhom⟩
  intro i
  rcases i with ⟨v, c⟩ | ⟨B, s⟩
  · exact hp0 v c
  · exact hw0 B s

end

end UnifiedPSD.RationalCompactDescription
