import GraphRationalityRestriction

/-!
# The signed block-allocation identity

Masking each rational edge objective by a finite vertex assignment keeps
its coefficients rational. An arbitrary global matrix is dominated by one
such assignment, and every assignment of local matrices is realized by an
actual supported correlation matrix.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalityAllocation

open GraphAllocation GraphRationality GraphRationalityRestriction
open GraphBlockGraphs GraphBlockExtraction GraphPoissonAllocation
open GraphPoweredLawTransport GraphPoweredRetention EdgeLawTransport
open FiniteBlockDecomposition AllocationPrinciple

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem objective_restrict_of_supported {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) (R : Matrix V V ℝ) (hR : SupportedCorrelation H R)
    (w : G.edgeSet → ℝ) :
    objective G w R = objective H (fun e => w (subgraphEdgeEmbedding hHG e)) R := by
  let f := subgraphEdgeEmbedding hHG
  have hp := powered_extendByZero hHG R hR 2 1 (by norm_num)
  have he (e : G.edgeSet) :
      extendByZero f (fun i => (R (edgeLeft H i) (edgeRight H i)) ^ 2) e =
        (R (edgeLeft G e) (edgeRight G e)) ^ 2 := by
    have hh := congrFun hp e
    simpa only [one_mul, poweredEdge, Real.rpow_two, sq_abs, f,
      GraphReciprocal.edgeLeft, GraphReciprocal.edgeRight, edgeLeft, edgeRight] using hh
  unfold objective
  calc
    (∑ e, w e * (R (edgeLeft G e) (edgeRight G e)) ^ 2) =
        ∑ e, extendByZero f (fun i => (R (edgeLeft H i) (edgeRight H i)) ^ 2) e * w e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [he, mul_comm]
    _ = ∑ i, (R (edgeLeft H i) (edgeRight H i)) ^ 2 * w (f i) :=
      extendByZero_pairing f _ w
    _ = _ := by simp only [f, mul_comm]

def assignedWeight (w : G.edgeSet → ℝ) (choice : V → Option (BlockIndex G))
    (B : BlockIndex G) (e : (blockGraph G B.val).edgeSet) : ℝ :=
  w (subgraphEdgeEmbedding (blockGraph_le G B.val) e) *
    (if choice (edgeLeft (blockGraph G B.val) e) = some B then 1 else 0) *
    (if choice (edgeRight (blockGraph G B.val) e) = some B then 1 else 0)

def assignedRationalWeight (w : G.edgeSet → ℚ) (choice : V → Option (BlockIndex G))
    (B : BlockIndex G) (e : (blockGraph G B.val).edgeSet) : ℚ :=
  w (subgraphEdgeEmbedding (blockGraph_le G B.val) e) *
    (if choice (edgeLeft (blockGraph G B.val) e) = some B then 1 else 0) *
    (if choice (edgeRight (blockGraph G B.val) e) = some B then 1 else 0)

omit [DecidableRel G.Adj] in
theorem cast_assignedRationalWeight (w : G.edgeSet → ℚ)
    (choice : V → Option (BlockIndex G)) (B : BlockIndex G) :
    (fun e => (assignedRationalWeight G w choice B e : ℝ)) =
      assignedWeight G (fun e => (w e : ℝ)) choice B := by
  funext e
  unfold assignedRationalWeight assignedWeight
  split_ifs <;> norm_num

/-- Exact value of a realized allocation as a sum of signed local objectives. -/
theorem allocated_objective_eq_sum (w : G.edgeSet → ℝ)
    (R : BlockIndex G → Matrix V V ℝ)
    (hR : ∀ B, SupportedCorrelation (blockGraph G B.val) (R B))
    (choice : V → Option (BlockIndex G)) :
    objective G w (allocatedMatrix R choice) =
      ∑ B, objective (blockGraph G B.val) (assignedWeight G w choice B) (R B) := by
  unfold objective
  simp_rw [allocatedMatrix_sq R choice (edgeLeft G) (edgeRight G) (edge_ne G),
    allocatedCoordinate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  have ht := objective_restrict_of_supported G (blockGraph_le G B.val) (R B) (hR B)
    (fun e => w e * (if choice (edgeLeft G e) = some B then 1 else 0) *
      (if choice (edgeRight G e) = some B then 1 else 0))
  change (∑ e, w e * ((if choice (edgeLeft G e) = some B then 1 else 0) *
      (if choice (edgeRight G e) = some B then 1 else 0) *
        (R B (edgeLeft G e) (edgeRight G e)) ^ 2)) = _
  calc
    _ = objective G (fun e => w e *
        (if choice (edgeLeft G e) = some B then 1 else 0) *
        (if choice (edgeRight G e) = some B then 1 else 0)) (R B) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := ht

/-- The graph decomposition supplies the first-moment identity for the
actual squared entries and hence a dominating finite vertex assignment. -/
theorem exists_dominating_allocation (w : G.edgeSet → ℝ)
    (M : Matrix V V ℝ) (hM : SupportedCorrelation G M) :
    ∃ R : BlockIndex G → Matrix V V ℝ,
      (∀ B, SupportedCorrelation (blockGraph G B.val) (R B)) ∧
      ∃ choice : V → Option (BlockIndex G),
        objective G w M ≤ ∑ B,
          objective (blockGraph G B.val) (assignedWeight G w choice B) (R B) := by
  classical
  obtain ⟨D, P, R, hD, hDoff, hP, hPS, hsum, hR, hout, hbudget, hentry, hpower⟩ :=
    exists_block_adapter G M hM
  let α : V → BlockIndex G → ℝ := fun v B => P B.val v v
  let Q : BlockIndex G → G.edgeSet → ℝ :=
    fun B e => (R B.val (edgeLeft G e) (edgeRight G e)) ^ 2
  have hα : ∀ v B, 0 ≤ α v B := fun v B => (hP B.val).diag_nonneg
  have hαbudget : ∀ v, ∑ B, α v B ≤ 1 := by
    intro v
    change (∑ B : BlockIndex G, P B.val v v) ≤ 1
    rw [Finset.sum_coe_sort (blocks G Finset.univ) (fun B : Finset V => P B v v)]
    exact hbudget v
  have hlocal : ∀ B : BlockIndex G, SupportedCorrelation (blockGraph G B.val) (R B.val) :=
    fun B => supported_block_of_global G B.val (R B.val) (hR B.val) (hout B.val)
  have hcoord (e : G.edgeSet) :
      targetCoordinate α Q (edgeLeft G) (edgeRight G) e =
        (M (edgeLeft G e) (edgeRight G e)) ^ 2 := by
    have hother : ∀ B : BlockIndex G, B ≠ edgeOwner G e →
        α (edgeLeft G e) B * α (edgeRight G e) B * Q B e = 0 := by
      intro B hB
      have hz := hout B.val _ _ (edge_ne G e) (not_owner_endpoint_outside G e B hB)
      simp [Q, hz]
    unfold targetCoordinate
    rw [Finset.sum_eq_single (edgeOwner G e) (fun B _ hB => hother B hB)
      (fun h => (h (Finset.mem_univ _)).elim)]
    obtain ⟨hu, hv⟩ := edgeOwner_contains G e
    have hp := (hpower (fun _ => 2) (by intro B _; norm_num)).2
      (edgeOwner G e).val (edgeOwner G e).property
      (edgeLeft G e) hu (edgeRight G e) hv (edge_ne G e)
    norm_num only [Real.rpow_two, sq_abs, div_self (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_one] at hp
    exact hp.symm
  obtain ⟨choice, hc⟩ := allocated_signed_selection α Q (edgeLeft G) (edgeRight G)
    (edge_ne G) hα hαbudget w
  refine ⟨fun B => R B.val, hlocal, choice, ?_⟩
  rw [← allocated_objective_eq_sum G w (fun B => R B.val) hlocal choice]
  simp_rw [hcoord] at hc
  simpa only [objective, Q,
    ← allocatedMatrix_sq (fun B : BlockIndex G => R B.val) choice
      (edgeLeft G) (edgeRight G) (edge_ne G)] using hc

end

end UnifiedPSD.GraphRationalityAllocation
