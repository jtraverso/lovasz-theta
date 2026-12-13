import GraphRationalityLocality
import GraphBlockInduced

/-!
# Rationality on the usual induced block vertices

The edge bijection between a spanning block and its induced graph preserves
every signed quadratic objective. Restriction and the proved identity
extension therefore preserve support values and universal rationality.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalityInduced

open GraphAllocation GraphRationality GraphRationalityLocality
open GraphBlockGraphs GraphBlockInduced GraphEmbeddingTransport
open GraphPoweredRetention GraphPoissonAllocation FiniteBlockDecomposition

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableEq W] in
theorem objective_pullback (f : G ↪g H) (hsurj : Function.Surjective f.mapEdgeSet)
    (w : H.edgeSet → ℝ) (R : Matrix W W ℝ) (hR : SupportedCorrelation H R) :
    objective G (fun e => w (f.mapEdgeSet e)) (R.submatrix f f) = objective H w R := by
  let e : G.edgeSet ≃ H.edgeSet := Equiv.ofBijective f.mapEdgeSet
    ⟨f.mapEdgeSet.injective, hsurj⟩
  have he (i : G.edgeSet) :
      (R.submatrix f f (edgeLeft G i) (edgeRight G i)) ^ 2 =
        (R (edgeLeft H (f.mapEdgeSet i)) (edgeRight H (f.mapEdgeSet i))) ^ 2 := by
    have hh := poweredEdge_submatrix f R hR 2 i
    simpa only [poweredEdge, Real.rpow_two, sq_abs,
      GraphReciprocal.edgeLeft, GraphReciprocal.edgeRight, edgeLeft, edgeRight] using hh
  unfold objective
  simp_rw [he]
  exact e.sum_comp (fun i => w i * (R (edgeLeft H i) (edgeRight H i)) ^ 2)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

def blockEdgeEquiv : (G.induce (S : Set V)).edgeSet ≃ (blockGraph G S).edgeSet :=
  Equiv.ofBijective (inducedBlockEmbedding G S).mapEdgeSet
    ⟨(inducedBlockEmbedding G S).mapEdgeSet.injective,
      inducedBlockEmbedding_edges_surjective G S⟩

theorem phi_blockGraph_eq_induce (w : (blockGraph G S).edgeSet → ℝ) :
    phi (blockGraph G S) w =
      phi (G.induce (S : Set V)) (fun e => w ((inducedBlockEmbedding G S).mapEdgeSet e)) := by
  let f := inducedBlockEmbedding G S
  have hsurj := inducedBlockEmbedding_edges_surjective G S
  apply le_antisymm
  · obtain ⟨R, hR, he⟩ := phi_attained (blockGraph G S) w
    rw [← he, ← objective_pullback f hsurj w R hR]
    exact objective_le_phi (G.induce (S : Set V)) _ _ (supported_submatrix f R hR)
  · obtain ⟨T, hT, he⟩ := phi_attained (G.induce (S : Set V))
      (fun e => w (f.mapEdgeSet e))
    let R := identityExtension S T
    have hR : SupportedCorrelation (blockGraph G S) R := identityExtension_supported G S T hT
    have hres : R.submatrix f f = T := identityExtension_restrict S T
    have hobj := objective_pullback f hsurj w R hR
    rw [hres] at hobj
    rw [← he, hobj]
    exact objective_le_phi (blockGraph G S) w R hR

theorem universallyRational_blockGraph_iff_induce :
    UniversallyRational (blockGraph G S) ↔ UniversallyRational (G.induce (S : Set V)) := by
  constructor
  · intro h w
    let e := blockEdgeEquiv G S
    let wH : (blockGraph G S).edgeSet → ℚ := fun a => w (e.symm a)
    obtain ⟨q, hq⟩ := h wH
    refine ⟨q, ?_⟩
    rw [phi_blockGraph_eq_induce G S] at hq
    have hw : (fun a => (wH ((inducedBlockEmbedding G S).mapEdgeSet a) : ℝ)) =
        (fun a => (w a : ℝ)) := by
      funext a
      change (w (e.symm (e a)) : ℝ) = (w a : ℝ)
      rw [e.symm_apply_apply]
    rwa [hw] at hq
  · intro h w
    obtain ⟨q, hq⟩ := h (fun e => w ((inducedBlockEmbedding G S).mapEdgeSet e))
    exact ⟨q, (phi_blockGraph_eq_induce G S _).trans hq⟩

/-- Universal rationality is equivalent to universal rationality of every
usual induced graph on a canonical nontrivial block. -/
theorem universallyRational_iff_induced_blocks :
    UniversallyRational G ↔
      ∀ B ∈ blocks G Finset.univ, UniversallyRational (G.induce (B : Set V)) := by
  rw [universallyRational_iff_blocks]
  simp only [universallyRational_blockGraph_iff_induce]

end

end UnifiedPSD.GraphRationalityInduced
