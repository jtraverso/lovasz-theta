import GraphPairCapacity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

open scoped BigOperators

namespace UnifiedPSD.GraphPoissonTopology

open PoissonRankTwo GeneralPairCapacity GraphPairCapacity

noncomputable section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def marginalMap (states : Ω → Finset E) (w : Ω → ℝ) (e : E) : ℝ :=
  ∑ ω, if e ∈ states ω then w ω else 0

def GoodWeights (states : Ω → Finset E) : Set (Ω → ℝ) :=
  {w | (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω) = 1 ∧
    ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) ≤
        Real.exp (∑ e, marginalMap states w e * a e)}

omit [Fintype E] in
theorem continuous_marginalMap (states : Ω → Finset E) :
    Continuous (marginalMap states : (Ω → ℝ) → E → ℝ) := by
  classical
  apply continuous_pi
  intro e
  apply continuous_finsetSum
  intro ω _
  by_cases h : e ∈ states ω
  · simpa only [marginalMap, ite_eq_left h] using (continuous_apply ω : Continuous (fun w : Ω → ℝ => w ω))
  · simpa only [marginalMap, ite_eq_right h] using
      (continuous_const : Continuous (fun _ : Ω → ℝ => (0 : ℝ)))

theorem isClosed_goodWeights (states : Ω → Finset E) : IsClosed (GoodWeights states) := by
  classical
  have hnonneg : IsClosed {w : Ω → ℝ | ∀ ω, 0 ≤ w ω} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun ω => isClosed_le continuous_const (continuous_apply ω))
  have hnorm : IsClosed {w : Ω → ℝ | (∑ ω, w ω) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have htest : IsClosed {w : Ω → ℝ | ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) ≤
        Real.exp (∑ e, marginalMap states w e * a e)} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro _
    apply isClosed_le
    · fun_prop
    · apply Real.continuous_exp.comp
      apply continuous_finsetSum
      intro e _
      exact ((continuous_apply e).comp (continuous_marginalMap states)).mul continuous_const
  exact hnonneg.inter (hnorm.inter htest)

theorem goodWeight_le_one (states : Ω → Finset E) (w : Ω → ℝ)
    (hw : w ∈ GoodWeights states) (ω : Ω) : w ω ≤ 1 := by
  rw [← hw.2.1]
  exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ ω)

theorem isCompact_goodWeights (states : Ω → Finset E) : IsCompact (GoodWeights states) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_goodWeights states)
  intro w hw
  exact ⟨hw.1, fun ω => goodWeight_le_one states w hw ω⟩

theorem law_iff_marginal_image (states : Ω → Finset E) (z : E → ℝ) :
    Nonempty (FinitePoissonLaw states z) ↔
      z ∈ marginalMap states '' GoodWeights states := by
  constructor
  · rintro ⟨law⟩
    have hm : marginalMap states law.weight = z := funext law.marginal
    refine ⟨law.weight, ⟨law.nonneg, law.normalized, ?_⟩, hm⟩
    rw [hm]
    exact law.poisson
  · rintro ⟨w, hw, rfl⟩
    exact ⟨{
      weight := w
      nonneg := hw.1
      normalized := hw.2.1
      marginal := fun _ => rfl
      poisson := hw.2.2 }⟩

theorem isCompact_finiteLaw_marginals (states : Ω → Finset E) :
    IsCompact {z : E → ℝ | Nonempty (FinitePoissonLaw states z)} := by
  have heq : {z : E → ℝ | Nonempty (FinitePoissonLaw states z)} =
      marginalMap states '' GoodWeights states := by
    ext z
    exact law_iff_marginal_image states z
  rw [heq]
  exact (isCompact_goodWeights states).image (continuous_marginalMap states)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Compactness of Poisson-admissible marginal vectors on all actual matchings
of a finite simple graph, without a matching-number restriction. -/
theorem isCompact_poissonAdmissible : IsCompact {z | PoissonAdmissible G z} :=
  isCompact_finiteLaw_marginals (fun s : MatchingState G => s.val)

theorem isClosed_poissonAdmissible : IsClosed {z | PoissonAdmissible G z} :=
  (isCompact_poissonAdmissible G).isClosed

end

end UnifiedPSD.GraphPoissonTopology
