import GraphRationalityInduced

/-! # Zero-weight extension across an induced graph embedding -/

open scoped BigOperators
namespace UnifiedPSD.GraphRationalityExtension
open GraphAllocation GraphRationality GraphEmbeddingTransport GraphBlockInduced
open GraphBlockGraphs GraphRationalityInduced EdgeLawTransport
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] in
theorem objective_extend_embedding (f : G ↪g H) (w : G.edgeSet → ℝ)
    (R : Matrix W W ℝ) (hR : SupportedCorrelation H R) :
    objective H (extendByZero f.mapEdgeSet w) R = objective G w (R.submatrix f f) := by
  unfold objective
  rw [extendByZero_pairing]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have h := poweredEdge_submatrix f R hR 2 e
  simpa only [GraphPoweredRetention.poweredEdge,Real.rpow_two,sq_abs,
    GraphReciprocal.edgeLeft,GraphReciprocal.edgeRight,GraphPoissonAllocation.edgeLeft,
    GraphPoissonAllocation.edgeRight] using h.symm

omit [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- The real extension occurs only in the correctness proof. -/
theorem supported_extension (f : G ↪g H) (T : Matrix V V ℝ)
    (hT : SupportedCorrelation G T) :
    ∃ R : Matrix W W ℝ,SupportedCorrelation H R ∧ R.submatrix f f = T := by
  classical
  let S : Finset W := Finset.univ.image f
  let g : V → ↥S := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro u v h
      exact f.injective (congrArg Subtype.val h)
    · intro w
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp w.property
      exact ⟨v,Subtype.ext hv⟩
  let e : G ≃g H.induce (S : Set W) := {
    toEquiv := Equiv.ofBijective g hg
    map_rel_iff' := by intro u v; exact f.map_adj_iff
  }
  let U := T.submatrix e.symm e.symm
  have hU : SupportedCorrelation (H.induce (S : Set W)) U :=
    supported_submatrix e.symm.toEmbedding T hT
  refine ⟨identityExtension S U,
    supported_global_of_block H S _ (identityExtension_supported H S U hU),?_⟩
  ext u v
  change identityExtension S U (e u).val (e v).val = T u v
  rw [identityExtension_on_subtype]
  change T (e.symm (e u)) (e.symm (e v)) = T u v
  simp only [e.symm_apply_apply]

theorem phi_embedding_extend (f : G ↪g H) (w : G.edgeSet → ℝ) :
    phi H (extendByZero f.mapEdgeSet w) = phi G w := by
  apply le_antisymm
  · obtain ⟨R,hR,he⟩ := phi_attained H (extendByZero f.mapEdgeSet w)
    rw [← he,objective_extend_embedding f w R hR]
    exact objective_le_phi G w _ (supported_submatrix f R hR)
  · obtain ⟨T,hT,he⟩ := phi_attained G w
    obtain ⟨R,hR,hres⟩ := supported_extension f T hT
    rw [← he,← hres,← objective_extend_embedding f w R hR]
    exact objective_le_phi H _ R hR

end
end UnifiedPSD.GraphRationalityExtension
