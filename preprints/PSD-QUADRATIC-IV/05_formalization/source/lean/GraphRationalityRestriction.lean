import GraphRationality

/-!
# Induced restriction and rational objectives

Diagonal masking followed by an independent identity block realizes
restriction on the original vertex type. Extension of rational edge weights
by zero preserves the actual objective, including arbitrary signs.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalityRestriction

open GraphAllocation GraphRationality GraphBlockGraphs GraphMatrixCut
open EdgeLawTransport GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def correlationMask (R : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ :=
  mask R S + Matrix.diagonal (fun v => if v ∈ S then 0 else 1)

theorem correlationMask_entry (R : Matrix V V ℝ) (S : Finset V)
    {u v : V} (huv : u ≠ v) :
    correlationMask R S u v = if u ∈ S ∧ v ∈ S then R u v else 0 := by
  simp [correlationMask, mask_entry, huv]

omit [DecidableRel G.Adj] in
theorem correlationMask_supported (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (S : Finset V) :
    SupportedCorrelation (blockGraph G S) (correlationMask R S) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.PosSemidef.add (mask_posSemidef R hR.1 S)
    apply Matrix.PosSemidef.diagonal
    intro v
    change (0 : ℝ) ≤ if v ∈ S then 0 else 1
    split <;> norm_num
  · intro v
    by_cases hv : v ∈ S <;> simp [correlationMask, mask_entry, hv, hR.2.1 v]
  · intro u v huv hn
    rw [correlationMask_entry R S huv]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp only [hu, hv, and_self, ite_true]
        exact hR.2.2 u v huv (fun h => hn ⟨h, hu, hv⟩)
      · simp [hv]
    · simp [hu]

def extendRational {E F : Type*} [Fintype E] [DecidableEq F]
    (f : E ↪ F) (w : E → ℚ) (j : F) : ℚ := ∑ i, if f i = j then w i else 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cast_extendRational {E F : Type*} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (f : E ↪ F) (w : E → ℚ) :
    (fun j => (extendRational f w j : ℝ)) = extendByZero f (fun i => (w i : ℝ)) := by
  funext j
  simp only [extendRational, extendByZero, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem objective_extendByZero {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) (w : H.edgeSet → ℝ) (R : Matrix V V ℝ) :
    objective G (extendByZero (subgraphEdgeEmbedding hHG) w) R = objective H w R := by
  exact extendByZero_pairing (subgraphEdgeEmbedding hHG) w
    (fun e => (R (edgeLeft G e) (edgeRight G e)) ^ 2)

theorem objective_mask_eq (S : Finset V) (w : (blockGraph G S).edgeSet → ℝ)
    (R : Matrix V V ℝ) :
    objective (blockGraph G S) w (correlationMask R S) = objective (blockGraph G S) w R := by
  apply Finset.sum_congr rfl
  intro e _
  have he := edge_adj (blockGraph G S) e
  rw [correlationMask_entry R S (edge_ne (blockGraph G S) e)]
  simp only [he.2.1, he.2.2, and_self, ite_true]

/-- Universal rationality passes to every induced vertex restriction,
represented here by the graph on V with the complementary vertices isolated. -/
theorem universallyRational_blockGraph (hG : UniversallyRational G) (S : Finset V) :
    UniversallyRational (blockGraph G S) := by
  apply (universallyRational_iff_attained (blockGraph G S)).mpr
  intro w
  let f := subgraphEdgeEmbedding (blockGraph_le G S)
  obtain ⟨q, R, hR, hval, hmax⟩ :=
    (universallyRational_iff_attained G).mp hG (extendRational f w)
  have heq (T : Matrix V V ℝ) :
      objective G (fun e => (extendRational f w e : ℝ)) T =
        objective (blockGraph G S) (fun e => (w e : ℝ)) T := by
    rw [cast_extendRational]
    exact objective_extendByZero G (blockGraph_le G S) _ T
  refine ⟨q, correlationMask R S, correlationMask_supported G R hR S, ?_, ?_⟩
  · rw [objective_mask_eq, ← heq, hval]
  · intro T hT
    rw [← heq]
    exact hmax T (supported_global_of_block G S T hT)

end

end UnifiedPSD.GraphRationalityRestriction
