import RationalRankTwoRecipe
import MatchingHomogeneous

/-! # A compact rational description of the assembled law at exponent two

For a rational supported matrix and the block models in Corollary 5.3, the
two rational tables define the actual sampling weights by a product. The
same law has the sharp marginals, all Poisson tests and all homogeneous
bounds. Its parameters are indexed by a polynomial-size type; no table of
global matchings is part of the description.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalCompactAssembly

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem GraphPairCapacity
  GraphPoissonAllocation RationalBlockAdapter RationalMatrixEntries
  RationalCompactSamples RationalRankTwoRecipe GeneralPairCapacity PoissonRankTwo
  BlockComposition MatchingGenerating MatchingHomogeneous RankTwoHomogeneous

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Sample := (V → Option (BlockIndex G)) × (BlockIndex G → SharedSample G)

def outputState (ω : Sample G) : Finset G.edgeSet :=
  gluedState (fun _ : BlockIndex G => sampleState G)
    (fun e => {edgeLeft G e, edgeRight G e}) ω.1 ω.2

theorem outputState_matching (ω : Sample G) : IsMatching G (outputState G ω) := by
  apply (matching_iff_incidence G _).mpr
  apply gluedState_matching
  intro B s
  exact (matching_iff_incidence G _).mp (sampleState_matching G s)

/-- The description stores only vertex-category and local pair-sample
probabilities. Its product weight is an exact probability law. -/
theorem exists_compact_rational_law (models : Models G) (M : Matrix V V ℝ)
    (hM : SupportedCorrelation G M) (hQ : RationalEntries M) :
    ∃ p : V → Option (BlockIndex G) → ℚ,
    ∃ w : BlockIndex G → SharedSample G → ℚ,
      (∀ v c, 0 ≤ p v c) ∧ (∀ v, ∑ c, p v c = 1) ∧
      (∀ B s, 0 ≤ w B s) ∧ (∀ B, ∑ s, w B s = 1) ∧
      ∃ law : FinitePoissonLaw (outputState G) (sharpMarginal G models M),
        (∀ ω, law.weight ω =
          (((∏ v, p v (ω.1 v)) * (∏ B, w B (ω.2 B)) : ℚ) : ℝ)) ∧
        (∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
          homogeneous (outputState G) law.weight a k ≤
            (∑ e, sharpMarginal G models M e * a e) ^ k / (k.factorial : ℝ)) := by
  classical
  obtain ⟨data⟩ := exists_rational_block_data G M hM hQ
  choose laws hlaws using exists_rational_local_law G models data
  choose w hw using hlaws
  let p : V → Option (BlockIndex G) → ℚ := categoryMass data
  have hp0 : ∀ v c, (0 : ℝ) ≤ p v c := fun v c => by
    exact_mod_cast categoryMass_nonneg data v c
  have hp1 : ∀ v, (∑ c, (p v c : ℝ)) = 1 := fun v => by
    exact_mod_cast categoryMass_sum data v
  let states : BlockIndex G → SharedSample G → Finset G.edgeSet :=
    fun _ => sampleState G
  have hmatch : ∀ B s, matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ states B s) := by
    intro B s
    exact (matching_iff_incidence G _).mp (sampleState_matching G s)
  let z : BlockIndex G → G.edgeSet → ℝ := extendedMarginals G models data
  let raw := glueFinitePoissonLaw (fun v c => (p v c : ℝ)) hp0 hp1 states
    (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z laws
  have ht : (fun e => ∑ B, (p (edgeLeft G e) (some B) : ℝ) *
      (p (edgeRight G e) (some B) : ℝ) * z B e) = sharpMarginal G models M := by
    funext e
    exact allocated_marginal_eq_sharp G models data e
  let law : FinitePoissonLaw (outputState G) (sharpMarginal G models M) := {
    weight := raw.weight
    nonneg := raw.nonneg
    normalized := raw.normalized
    marginal := by
      intro e
      rw [← ht]
      exact raw.marginal e
    poisson := by
      intro a ha
      rw [← ht]
      exact raw.poisson a ha }
  refine ⟨p, w, ?_, ?_, ?_, ?_, law, ?_, ?_⟩
  · exact categoryMass_nonneg data
  · exact categoryMass_sum data
  · intro B s
    have h : (0 : ℝ) ≤ w B s := by rw [← hw]; exact (laws B).nonneg s
    exact_mod_cast h
  · intro B
    have h : (∑ s, (w B s : ℝ)) = 1 := by
      simp_rw [← hw]
      exact (laws B).normalized
    exact_mod_cast h
  · intro ω
    change independentWeight (fun v c => (p v c : ℝ)) ω.1 *
      independentWeight (fun B => (laws B).weight) ω.2 = _
    simp only [independentWeight, hw, Rat.cast_mul, Rat.cast_prod]
  · intro a ha k
    have hlocal : ∀ B (a : G.edgeSet → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneous (states B) (laws B).weight a k ≤
          (∑ e, z B e * a e) ^ k / (k.factorial : ℝ) := by
      intro B a ha k
      exact homogeneous_bounds (sampleState G) (sampleState_card_le_two G)
        (z B) (laws B) a ha k
    have h := glueFinitePoissonLaw_homogeneous
      (fun v c => (p v c : ℝ)) hp0 hp1 states
      (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z laws hlocal a ha k
    have hsum : (∑ e, (∑ B, (p (edgeLeft G e) (some B) : ℝ) *
        (p (edgeRight G e) (some B) : ℝ) * z B e) * a e) =
        ∑ e, sharpMarginal G models M e * a e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [congrFun ht e]
    rw [hsum] at h
    exact h

/-- The compact product description pushes forward to the canonical space
of graph matchings. Its masses remain rational and the same law satisfies
every homogeneous bound. -/
theorem exists_rational_matching_law (models : Models G) (M : Matrix V V ℝ)
    (hM : SupportedCorrelation G M) (hQ : RationalEntries M) :
    ∃ law : FinitePoissonLaw (fun s : MatchingState G => s.val) (sharpMarginal G models M),
      (∀ s, ∃ q : ℚ, law.weight s = (q : ℝ)) ∧
      (∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneous (fun s : MatchingState G => s.val) law.weight a k ≤
          (∑ e, sharpMarginal G models M e * a e) ^ k / (k.factorial : ℝ)) := by
  classical
  obtain ⟨p, w, _, _, _, _, raw, hweight, hhom⟩ :=
    exists_compact_rational_law G models M hM hQ
  let target : Sample G → MatchingState G := fun s =>
    ⟨outputState G s, outputState_matching G s⟩
  let law := pushforwardLaw (outputState G) (fun s : MatchingState G => s.val)
    target (fun _ => rfl) _ raw
  refine ⟨law, ?_, ?_⟩
  · intro s
    exact RationalPairLaws.rational_pushforwardWeight target raw.weight
      (fun ω => ⟨(∏ v, p v (ω.1 v)) * (∏ B, w B (ω.2 B)), hweight ω⟩) s
  · intro a ha k
    change homogeneous _ (pushforwardWeight target raw.weight) a k ≤ _
    rw [GraphReciprocalHomogeneous.homogeneous_pushforward (outputState G)
      (fun s : MatchingState G => s.val) target (fun _ => rfl)]
    exact hhom a ha k

end

end UnifiedPSD.RationalCompactAssembly
