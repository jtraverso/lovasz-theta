import FiniteHomogeneous
import GraphReciprocal
import GraphPoweredRetention

/-! # The homogeneous bounds for the reciprocal-proposal graph law -/

open scoped BigOperators

namespace UnifiedPSD.GraphReciprocalHomogeneous

open PoissonRankTwo GraphAllocation GraphPairCapacity GraphReciprocal
open GraphPoweredRetention ReciprocalProposals GeneralPairCapacity
open BlockComposition RankTwoHomogeneous FiniteHomogeneous

noncomputable section

variable {E Ω Ω' : Type*} [Fintype E] [DecidableEq E]
  [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

omit [Fintype E] [DecidableEq E] in
theorem homogeneous_pushforward (states : Ω → Finset E) (states' : Ω' → Finset E)
    (f : Ω → Ω') (hf : ∀ ω, states' (f ω) = states ω)
    (w : Ω → ℝ) (a : E → ℝ) (k : ℕ) :
    homogeneous states' (pushforwardWeight f w) a k = homogeneous states w a k := by
  unfold homogeneous
  rw [pushforwardWeight_sum]
  simp_rw [hf]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The same matching law has exact powered marginals, the Poisson product
comparison, and every homogeneous bound claimed in Proposition 5.1. -/
theorem triangleFree_homogeneous_full_retention (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (r : ℝ) (hr : 4 ≤ r) :
    ∃ law : FinitePoissonLaw (fun s : MatchingState G => s.val) (poweredEdge G R r),
      ∀ (a : G.edgeSet → ℝ), (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneous (fun s : MatchingState G => s.val) law.weight a k ≤
          (∑ e, poweredEdge G R r e * a e) ^ k / (k.factorial : ℝ) := by
  let p : G.edgeSet → ℝ := fun e => |R (edgeLeft G e) (edgeRight G e)| ^ (r / 2)
  let α := edgeProposal (edgeLeft G) (edgeRight G) p
  have hp : ∀ e, 0 ≤ p e := fun e => Real.rpow_nonneg (abs_nonneg _) _
  have hα : ∀ v e, 0 ≤ α v e := edgeProposal_nonneg _ _ p hp
  have hb : ∀ v, ∑ e, α v e ≤ 1 := by
    intro v
    rw [sum_incident_edge_value G R hR]
    exact supported_neighbor_proposal_budget G hG R hR r hr v
  let z : G.edgeSet → ℝ := fun e => α (edgeLeft G e) e * α (edgeRight G e) e
  have hz : z = poweredEdge G R r := by
    funext e
    change edgeProposal _ _ p _ e * edgeProposal _ _ p _ e = _
    rw [edgeProposal_endpoints]
    dsimp [p, poweredEdge]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  rw [← hz]
  let raw := proposalLaw α hα hb (edgeLeft G) (edgeRight G) (edge_endpoints_distinct G)
  let law := pushforwardLaw _ (fun s : MatchingState G => s.val)
    (graphProposalState G) (fun _ => rfl) z raw
  refine ⟨law, ?_⟩
  intro a ha k
  change homogeneous _ (pushforwardWeight (graphProposalState G) raw.weight) a k ≤ _
  rw [homogeneous_pushforward _ _ (graphProposalState G) (fun _ => rfl)]
  apply homogeneous_of_inclusion _ raw.weight z a
    (fun e => mul_nonneg (hα _ _) (hα _ _)) ha _ k
  exact proposal_inclusion_le α hα hb (edgeLeft G) (edgeRight G) (edge_endpoints_distinct G)

end

end UnifiedPSD.GraphReciprocalHomogeneous
