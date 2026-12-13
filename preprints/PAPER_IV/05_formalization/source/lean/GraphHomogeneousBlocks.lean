import GraphHomogeneousAllocation
import GraphBlockLocality

/-! Homogeneous bounds for the same global law obtained from an arbitrary
supported PSD matrix, whenever its local blocks have matching rank at most two. -/

open scoped BigOperators
namespace UnifiedPSD.GraphHomogeneousBlocks
open GraphHomogeneousAllocation GraphPairCapacity GraphAllocation GraphPoweredRetention
  GraphPoissonAllocation GraphBlockGraphs GraphBlockExtraction GraphBlockLocality
  GraphPoweredLawTransport EdgeLawTransport FiniteBlockDecomposition
  PoissonRankTwo GeneralPairCapacity RankTwoHomogeneous GraphReciprocalHomogeneous

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem rankTwo_homogeneous_extend (hHG : H ≤ G) (hnu : matchingNumber H ≤ 2)
    (z : H.edgeSet → ℝ) (hz : PoissonAdmissible H z) :
    HomogeneousPoissonAdmissible G (extendByZero (subgraphEdgeEmbedding hHG) z) := by
  obtain ⟨law⟩ := hz
  let f := subgraphEdgeEmbedding hHG
  let states : MatchingState H → Finset G.edgeSet := fun s => s.val.map f
  let target : MatchingState H → MatchingState G := fun s =>
    ⟨s.val.map f, by
      intro e he e' he' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he'
      exact s.property hi hj (fun h => hne (congrArg f h))⟩
  let raw := mapLaw f (fun s : MatchingState H => s.val) z law
  let out := pushforwardLaw states (fun s : MatchingState G => s.val) target (fun _ => rfl) _ raw
  refine ⟨out, ?_⟩
  intro a ha k
  change homogeneous _ (pushforwardWeight target raw.weight) a k ≤ _
  rw [homogeneous_pushforward states (fun s : MatchingState G => s.val) target (fun _ => rfl)]
  apply homogeneous_bounds states _ _ raw a ha k
  intro s
  rw [Finset.card_map]
  exact (matchingNumber_le_iff H 2).mp hnu s.val s.property

variable (G)

/-- The factor is allowed to vary from block to block, and every exponent
may vary as well. All PSD pieces and vertex budgets are extracted from M. -/
theorem heterogeneous_homogeneous_of_rankTwo_blocks
    (r t : Finset V → ℝ) (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (hnu : ∀ B ∈ blocks G Finset.univ, matchingNumber (blockGraph G B) ≤ 2)
    (ht0 : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht : ∀ B ∈ blocks G Finset.univ, t B ≤ kappa (blockGraph G B) (r B))
    (M : Matrix V V ℝ) (hM : SupportedCorrelation G M) :
    HomogeneousPoissonAdmissible G (blockMarginal G r t M) := by
  classical
  obtain ⟨D, P, R, hD, hDoff, hP, hPS, hsum, hR, hout, hbudget, hentry, hpower⟩ :=
    exists_block_adapter G M hM
  obtain ⟨hpb, hpe⟩ := hpower r hr
  let α : V → BlockIndex G → ℝ := fun v B => (P B.val v v) ^ (r B.val / 2)
  let z : BlockIndex G → G.edgeSet → ℝ :=
    fun B e => t B.val * poweredEdge G (R B.val) (r B.val) e
  have hα : ∀ v B, 0 ≤ α v B := by
    intro v B
    exact Real.rpow_nonneg (hP B.val).diag_nonneg _
  have hαbudget : ∀ v, ∑ B, α v B ≤ 1 := by
    intro v
    change (∑ B : BlockIndex G, (P B.val v v) ^ (r B.val / 2)) ≤ 1
    rw [Finset.sum_coe_sort (blocks G Finset.univ)
      (fun B : Finset V => (P B v v) ^ (r B / 2))]
    exact hpb v
  have hz : ∀ B, HomogeneousPoissonAdmissible G (z B) := by
    intro B
    have hRB := supported_block_of_global G B.val (R B.val) (hR B.val) (hout B.val)
    have ht1 := (ht B.val B.property).trans (kappa_le_one (blockGraph G B.val) (r B.val))
    have hlocal := (le_kappa_iff (blockGraph G B.val) (r B.val) (t B.val)
      (ht0 B.val B.property) ht1).mp (ht B.val B.property) (R B.val) hRB
    have he := rankTwo_homogeneous_extend (blockGraph_le G B.val) (hnu B.val B.property) _ hlocal
    rw [powered_extendByZero (blockGraph_le G B.val) (R B.val) hRB
      (r B.val) (t B.val) (by linarith [hr B.val B.property])] at he
    exact he
  have halloc := homogeneousAdmissible_allocate G α hα hαbudget z hz
  have heq : (fun e => ∑ B, α (edgeLeft G e) B * α (edgeRight G e) B * z B e) =
      blockMarginal G r t M := by
    funext e
    have hother : ∀ B : BlockIndex G, B ≠ edgeOwner G e →
        α (edgeLeft G e) B * α (edgeRight G e) B * z B e = 0 := by
      intro B hB
      have hzero := hout B.val _ _ (edge_ne G e) (not_owner_endpoint_outside G e B hB)
      change _ * _ * (t B.val * |R B.val (edgeLeft G e) (edgeRight G e)| ^ r B.val) = 0
      rw [hzero, abs_zero, Real.zero_rpow (by linarith [hr B.val B.property]),
        mul_zero, mul_zero]
    rw [Finset.sum_eq_single (edgeOwner G e) (fun B _ hB => hother B hB)
      (fun h => (h (Finset.mem_univ _)).elim)]
    obtain ⟨hu, hv⟩ := edgeOwner_contains G e
    have he := hpe (edgeOwner G e).val (edgeOwner G e).property
      (edgeLeft G e) hu (edgeRight G e) hv (edge_ne G e)
    change _ * _ * (t _ * |R _ (edgeLeft G e) (edgeRight G e)| ^ r _) =
      t _ * |M (edgeLeft G e) (edgeRight G e)| ^ r _
    rw [he]
    dsimp [α]
    ring
  rwa [heq] at halloc

end
end UnifiedPSD.GraphHomogeneousBlocks
