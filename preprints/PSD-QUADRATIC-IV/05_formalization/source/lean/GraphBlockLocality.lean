import GraphPoweredLawTransport

/-!
# Exact block locality of powered Poisson retention

The sufficiency direction starts with an arbitrary supported correlation
matrix, extracts its PSD block pieces, and applies categorical allocation to
the resulting diagonal powers. Necessity restricts a global law to one block.
No local decomposition or matrix budget is assumed by either conclusion.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphBlockLocality

open GraphAllocation GraphBlockGraphs GraphBlockExtraction
open GraphPairCapacity GraphPoissonAllocation GraphPoweredRetention
open GraphPoweredLawTransport EdgeLawTransport FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def blockMarginal (r t : Finset V → ℝ) (R : Matrix V V ℝ) (e : G.edgeSet) : ℝ :=
  t (edgeOwner G e).val * poweredEdge G R (r (edgeOwner G e).val) e

/-- The global heterogeneous law, constructed from local block laws and an
arbitrary supported matrix. This is the sufficiency part of block locality. -/
theorem heterogeneous_poisson_of_local
    (r t : Finset V → ℝ) (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (hlocal : ∀ B ∈ blocks G Finset.univ, ∀ R : Matrix V V ℝ,
      SupportedCorrelation (blockGraph G B) R →
      PoissonAdmissible (blockGraph G B)
        (fun e => t B * poweredEdge (blockGraph G B) R (r B) e))
    (M : Matrix V V ℝ) (hM : SupportedCorrelation G M) :
    PoissonAdmissible G (blockMarginal G r t M) := by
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
  have hz : ∀ B, PoissonAdmissible G (z B) := by
    intro B
    have hRB := supported_block_of_global G B.val (R B.val) (hR B.val) (hout B.val)
    exact poissonAdmissible_extend (blockGraph_le G B.val) (R B.val) hRB
      (r B.val) (t B.val) (by linarith [hr B.val B.property])
      (hlocal B.val B.property (R B.val) hRB)
  have halloc := poissonAdmissible_allocate G α hα hαbudget z hz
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
  rw [heq] at halloc
  exact halloc

/-- Every blockwise law is necessary, by placing its supported matrix in
the whole graph and then restricting the global matching law to that block. -/
theorem local_of_heterogeneous_poisson
    (r t : Finset V → ℝ)
    (hglobal : ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (blockMarginal G r t R)) :
    ∀ B ∈ blocks G Finset.univ, ∀ R : Matrix V V ℝ,
      SupportedCorrelation (blockGraph G B) R →
      PoissonAdmissible (blockGraph G B)
        (fun e => t B * poweredEdge (blockGraph G B) R (r B) e) := by
  classical
  intro B hB R hR
  obtain ⟨law⟩ := hglobal R (supported_global_of_block G B R hR)
  let f := subgraphEdgeEmbedding (blockGraph_le G B)
  have hlaw := restrictGraphLaw (blockGraph_le G B) (blockMarginal G r t R) law
  have heq : (fun e => blockMarginal G r t R (f e)) =
      (fun e => t B * poweredEdge (blockGraph G B) R (r B) e) := by
    funext e
    have hadj := edge_adj (blockGraph G B) e
    have howner : (edgeOwner G (f e)).val = B := by
      have hh := edgeOwner_unique G (f e) ⟨B, hB⟩ hadj.2.1 hadj.2.2
      exact (congrArg Subtype.val hh).symm
    dsimp [blockMarginal]
    rw [howner]
    rfl
  change PoissonAdmissible (blockGraph G B) _
  exact ⟨heq ▸ hlaw⟩

/-- The heterogeneous feasible region is exactly the product of the local
closed intervals, on the actual raw powered sparse PSD image. -/
theorem heterogeneous_retention_iff
    (r t : Finset V → ℝ) (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (ht₀ : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B)
    (ht₁ : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (blockMarginal G r t R)) ↔
      ∀ B ∈ blocks G Finset.univ, t B ≤ kappa (blockGraph G B) (r B) := by
  constructor
  · intro hg B hB
    exact (le_kappa_iff (blockGraph G B) (r B) (t B) (ht₀ B hB) (ht₁ B hB)).mpr
      (local_of_heterogeneous_poisson G r t hg B hB)
  · intro hl R hR
    apply heterogeneous_poisson_of_local G r t hr _ R hR
    intro B hB
    exact (le_kappa_iff (blockGraph G B) (r B) (t B) (ht₀ B hB) (ht₁ B hB)).mp
      (hl B hB)

/-- A common factor is feasible globally exactly when it is feasible on
every canonical block. The edgeless case has no local constraints. -/
theorem le_kappa_iff_blocks (r t : ℝ) (hr : 2 ≤ r) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ kappa G r ↔ ∀ B ∈ blocks G Finset.univ, t ≤ kappa (blockGraph G B) r := by
  rw [le_kappa_iff G r t ht₀ ht₁]
  exact heterogeneous_retention_iff G (fun _ => r) (fun _ => t)
    (fun _ _ => hr) (fun _ _ => ht₀) (fun _ _ => ht₁)

/-- The exact uniform constant is the finite minimum of its block values. -/
theorem kappa_eq_min_blocks (r : ℝ) (hr : 2 ≤ r)
    (hne : (blocks G (Finset.univ : Finset V)).Nonempty) :
    kappa G r = (blocks G Finset.univ).inf' hne
      (fun B => kappa (blockGraph G B) r) := by
  let a := (blocks G Finset.univ).inf' hne (fun B => kappa (blockGraph G B) r)
  have ha₀ : 0 ≤ a := Finset.le_inf' hne _
    (fun B _ => kappa_nonneg (blockGraph G B) r)
  have ha₁ : a ≤ 1 := by
    obtain ⟨B, hB⟩ := hne
    exact (Finset.inf'_le _ hB).trans (kappa_le_one (blockGraph G B) r)
  apply le_antisymm
  · apply Finset.le_inf'
    exact (le_kappa_iff_blocks G r (kappa G r) hr
      (kappa_nonneg G r) (kappa_le_one G r)).mp le_rfl
  · apply (le_kappa_iff_blocks G r a hr ha₀ ha₁).mpr
    intro B hB
    exact Finset.inf'_le _ hB

/-- The empty-block convention gives one, matching the edgeless graph law. -/
theorem kappa_eq_one_of_no_blocks (r : ℝ)
    (h : blocks G (Finset.univ : Finset V) = ∅) : kappa G r = 1 := by
  apply edgeless_kappa_eq_one G _ r
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  let ee : G.edgeSet := ⟨e, he⟩
  have hb := (edgeOwner G ee).property
  simp [h] at hb

end

end UnifiedPSD.GraphBlockLocality
