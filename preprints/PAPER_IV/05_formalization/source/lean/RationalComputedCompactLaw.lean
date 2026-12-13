import RationalComputedCompactTables
import RationalCompactAssembly

/-! # Correctness of the computed compact rational description

One run supplies the vertex-category and shared local pair-sample tables.
Their product realizes the sharp marginals, all Poisson tests, and every
homogeneous comparison simultaneously. The proof reuses the verified
block-composition theorem; it makes no choice of a numerical coefficient.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedCompactLaw

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem GraphPairCapacity
  GraphPoissonAllocation RationalBlockAdapter RationalCompactSamples
  RationalRankTwoRecipe GeneralPairCapacity PoissonRankTwo
  RationalComputedCompactTables RationalEffectiveCut RationalCompactAssembly
  BlockComposition MatchingGenerating MatchingHomogeneous RankTwoHomogeneous

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The compact probability table is the value of an executable rational
program. Real PSD realizations and local probability-law witnesses occur
only in this correctness statement, never in the program's input/output. -/
theorem compute_correct (ρ : Finset V → ℚ) (models : Models G)
    (hρ : ∀ B, ρ B.val = factorTwo (models B)) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (realMatrix Q)) :
    ∃ tab : Tables G, compute G ρ Q = some tab ∧
      (∀ v c, 0 ≤ tab.p v c) ∧ (∀ v, ∑ c, tab.p v c = 1) ∧
      (∀ B s, 0 ≤ tab.w B s) ∧ (∀ B, ∑ s, tab.w B s = 1) ∧
      ∃ law : FinitePoissonLaw (outputState G) (sharpMarginal G models (realMatrix Q)),
        (∀ ω, law.weight ω =
          (((∏ v, tab.p v (ω.1 v)) * (∏ B, tab.w B (ω.2 B)) : ℚ) : ℝ)) ∧
        (∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
          homogeneous (outputState G) law.weight a k ≤
            (∑ e, sharpMarginal G models (realMatrix Q) e * a e) ^ k /
              (k.factorial : ℝ)) := by
  classical
  obtain ⟨out, tab, _, htab, data, _, hp, hlocal⟩ :=
    RationalComputedCompactTables.compute_correct G ρ models hρ Q hQ
  choose laws hw using hlocal
  have hp0 : ∀ v c, (0 : ℝ) ≤ tab.p v c := by
    intro v c
    rw [hp]
    exact_mod_cast categoryMass_nonneg data v c
  have hp1 : ∀ v, (∑ c, (tab.p v c : ℝ)) = 1 := by
    intro v
    simp only [hp]
    exact_mod_cast categoryMass_sum data v
  let states : BlockIndex G → SharedSample G → Finset G.edgeSet :=
    fun _ => sampleState G
  have hmatch : ∀ B s, matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ states B s) := by
    intro B s
    exact (matching_iff_incidence G _).mp (sampleState_matching G s)
  let z : BlockIndex G → G.edgeSet → ℝ := extendedMarginals G models data
  let raw := glueFinitePoissonLaw (fun v c => (tab.p v c : ℝ)) hp0 hp1 states
    (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z laws
  have ht : (fun e => ∑ B, (tab.p (edgeLeft G e) (some B) : ℝ) *
      (tab.p (edgeRight G e) (some B) : ℝ) * z B e) =
      sharpMarginal G models (realMatrix Q) := by
    funext e
    simp only [hp, categoryMass]
    exact allocated_marginal_eq_sharp G models data e
  let law : FinitePoissonLaw (outputState G) (sharpMarginal G models (realMatrix Q)) := {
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
  refine ⟨tab, htab, ?_, ?_, ?_, ?_, law, ?_, ?_⟩
  · intro v c
    exact_mod_cast hp0 v c
  · intro v
    exact_mod_cast hp1 v
  · intro B s
    have h : (0 : ℝ) ≤ tab.w B s := by rw [← hw]; exact (laws B).nonneg s
    exact_mod_cast h
  · intro B
    have h : (∑ s, (tab.w B s : ℝ)) = 1 := by
      simp_rw [← hw]
      exact (laws B).normalized
    exact_mod_cast h
  · intro ω
    change independentWeight (fun v c => (tab.p v c : ℝ)) ω.1 *
      independentWeight (fun B => (laws B).weight) ω.2 = _
    simp only [independentWeight, hw, Rat.cast_mul, Rat.cast_prod]
  · intro a ha k
    have hlocal' : ∀ B (a : G.edgeSet → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneous (states B) (laws B).weight a k ≤
          (∑ e, z B e * a e) ^ k / (k.factorial : ℝ) := by
      intro B a ha k
      exact homogeneous_bounds (sampleState G) (sampleState_card_le_two G)
        (z B) (laws B) a ha k
    have h := glueFinitePoissonLaw_homogeneous
      (fun v c => (tab.p v c : ℝ)) hp0 hp1 states
      (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z laws hlocal' a ha k
    have hsum : (∑ e, (∑ B, (tab.p (edgeLeft G e) (some B) : ℝ) *
        (tab.p (edgeRight G e) (some B) : ℝ) * z B e) * a e) =
        ∑ e, sharpMarginal G models (realMatrix Q) e * a e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [congrFun ht e]
    rw [hsum] at h
    exact h

end UnifiedPSD.RationalComputedCompactLaw
