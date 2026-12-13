import MatchingHomogeneous
import GraphPoissonAllocation
import GraphReciprocalHomogeneous

/-!
# Homogeneous Poisson laws on canonical graph matchings

Categorical composition is transported to the graph's actual matching
state space. Its exact marginals, product-Poisson comparison, and every
homogeneous bound are assertions about one and the same law.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphHomogeneousAllocation

open GraphPairCapacity GraphPoissonAllocation GraphReciprocalHomogeneous
open PoissonRankTwo GeneralPairCapacity BlockComposition
open AllocationPrinciple MatchingGenerating MatchingHomogeneous RankTwoHomogeneous

noncomputable section

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def HomogeneousPoissonAdmissible (z : G.edgeSet → ℝ) : Prop :=
  ∃ law : FinitePoissonLaw (fun s : MatchingState G => s.val) z,
    ∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
      homogeneous (fun s : MatchingState G => s.val) law.weight a k ≤
        (∑ e, z e * a e) ^ k / (k.factorial : ℝ)

theorem homogeneousAdmissible_of_rank_two (hnu : matchingNumber G ≤ 2)
    (z : G.edgeSet → ℝ) (hz : PoissonAdmissible G z) : HomogeneousPoissonAdmissible G z := by
  obtain ⟨law⟩ := hz
  exact ⟨law, graph_homogeneous_bounds G hnu z law⟩

theorem homogeneousAdmissible_allocate (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (z : B → G.edgeSet → ℝ) (hz : ∀ b, HomogeneousPoissonAdmissible G (z b)) :
    HomogeneousPoissonAdmissible G (fun e =>
      ∑ b, α (edgeLeft G e) b * α (edgeRight G e) b * z b e) := by
  classical
  choose laws hlaws using hz
  let states : B → MatchingState G → Finset G.edgeSet := fun _ s => s.val
  have hm : ∀ b s, matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ states b s) := by
    intro b s
    exact (matching_iff_incidence G s.val).mp s.property
  let out : ((V → Option B) × (B → MatchingState G)) → Finset G.edgeSet :=
    fun ω => gluedState states (fun e => {edgeLeft G e, edgeRight G e}) ω.1 ω.2
  have hout : ∀ ω, IsMatching G (out ω) := by
    intro ω
    apply (matching_iff_incidence G (out ω)).mpr
    exact gluedState_matching states (fun e => {edgeLeft G e, edgeRight G e}) hm ω.1 ω.2
  let target : ((V → Option B) × (B → MatchingState G)) → MatchingState G :=
    fun ω => ⟨out ω, hout ω⟩
  let raw := allocatedPoissonLaw α hα hbudget states
    (edgeLeft G) (edgeRight G) (edge_ne G) hm z laws
  let law := pushforwardLaw out (fun s : MatchingState G => s.val) target (fun _ => rfl) _ raw
  refine ⟨law, ?_⟩
  intro a ha k
  change homogeneous _ (pushforwardWeight target raw.weight) a k ≤ _
  rw [homogeneous_pushforward out (fun s : MatchingState G => s.val) target (fun _ => rfl)]
  exact allocatedPoissonLaw_homogeneous α hα hbudget states
    (edgeLeft G) (edgeRight G) (edge_ne G) hm z laws hlaws a ha k

end

end UnifiedPSD.GraphHomogeneousAllocation
