import GraphRationalityInduced

/-! # Universal rationality under actual graph isomorphisms and induced embeddings -/

namespace UnifiedPSD.GraphRationalityEmbedding

open GraphAllocation GraphRationality GraphRationalityInduced GraphRationalityRestriction
open GraphEmbeddingTransport

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem phi_iso (f : G ≃g H) (w : H.edgeSet → ℝ) :
    phi G (fun e => w (f.mapEdgeSet e)) = phi H w := by
  have hsurj : Function.Surjective f.toEmbedding.mapEdgeSet := f.mapEdgeSet.surjective
  apply le_antisymm
  · obtain ⟨T,hT,he⟩ := phi_attained G (fun e => w (f.mapEdgeSet e))
    let R := T.submatrix f.symm f.symm
    have hR : SupportedCorrelation H R := supported_submatrix f.symm.toEmbedding T hT
    have hres : R.submatrix f f = T := by ext i j; simp [R]
    have hh := objective_pullback f.toEmbedding hsurj w R hR
    change objective G (fun e => w (f.mapEdgeSet e)) (R.submatrix f f) = objective H w R at hh
    rw [hres] at hh
    rw [← he, hh]
    exact objective_le_phi H w R hR
  · obtain ⟨R,hR,he⟩ := phi_attained H w
    rw [← he, ← objective_pullback f.toEmbedding hsurj w R hR]
    exact objective_le_phi G _ _ (supported_submatrix f.toEmbedding R hR)

theorem universallyRational_iso (f : G ≃g H) (hH : UniversallyRational H) :
    UniversallyRational G := by
  intro w
  let wH : H.edgeSet → ℚ := fun e => w (f.mapEdgeSet.symm e)
  obtain ⟨q,hq⟩ := hH wH
  refine ⟨q,?_⟩
  have he := phi_iso f (fun e => (wH e : ℝ))
  have hw : (fun e => (wH (f.mapEdgeSet e) : ℝ)) = (fun e => (w e : ℝ)) := by
    funext e
    change (w (f.mapEdgeSet.symm (f.mapEdgeSet e)) : ℝ) = (w e : ℝ)
    rw [Equiv.symm_apply_apply]
  rw [hw] at he
  exact he.trans hq

theorem universallyRational_iso_iff (f : G ≃g H) :
    UniversallyRational G ↔ UniversallyRational H :=
  ⟨universallyRational_iso f.symm,universallyRational_iso f⟩

theorem universallyRational_induce (hG : UniversallyRational G) (S : Finset V) :
    UniversallyRational (G.induce (S : Set V)) :=
  (universallyRational_blockGraph_iff_induce G S).mp
    (universallyRational_blockGraph G hG S)

/-- Universal rationality is inherited by every induced graph embedding. -/
theorem universallyRational_embedding (f : G ↪g H) (hH : UniversallyRational H) :
    UniversallyRational G := by
  classical
  let S : Finset W := Finset.univ.image f
  let g : V → {w // w ∈ (S : Set W)} := fun v =>
    ⟨f v, Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro u v he
      exact f.injective (congrArg Subtype.val he)
    · intro w
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp w.property
      exact ⟨v,Subtype.ext hv⟩
  let e : G ≃g H.induce (S : Set W) := {
    toEquiv := Equiv.ofBijective g hg
    map_rel_iff' := by intro u v; exact f.map_adj_iff
  }
  exact universallyRational_iso e (universallyRational_induce hH S)

end

end UnifiedPSD.GraphRationalityEmbedding
