import GraphRationalityEmbedding
import Mathlib.NumberTheory.Real.Irrational

/-! # Irrational support witnesses with ternary rational weights transfer to induced supergraphs -/

namespace UnifiedPSD.GraphRationalWitness

open GraphAllocation GraphRationality GraphRationalityRestriction GraphRationalityInduced
open GraphRationalityEmbedding GraphBlockGraphs EdgeLawTransport

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def TernaryIrrationalWitness (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ w : G.edgeSet → ℚ, (∀ e, w e ∈ ({-1,0,1} : Set ℚ)) ∧
    Irrational (phi G (fun e => (w e : ℝ)))

theorem phi_zeroExtension (S : Finset V) (w : (blockGraph G S).edgeSet → ℚ) :
    phi G (fun e => (extendRational (subgraphEdgeEmbedding (blockGraph_le G S)) w e : ℝ)) =
      phi (blockGraph G S) (fun e => (w e : ℝ)) := by
  let f := subgraphEdgeEmbedding (blockGraph_le G S)
  have heq (R : Matrix V V ℝ) :
      objective G (fun e => (extendRational f w e : ℝ)) R =
      objective (blockGraph G S) (fun e => (w e : ℝ)) R := by
    rw [cast_extendRational]
    exact objective_extendByZero G (blockGraph_le G S) _ R
  apply le_antisymm
  · obtain ⟨R,hR,hv⟩ := phi_attained G (fun e => (extendRational f w e : ℝ))
    rw [← hv,heq,← objective_mask_eq G S _ R]
    exact objective_le_phi _ _ _ (correlationMask_supported G R hR S)
  · obtain ⟨T,hT,hv⟩ := phi_attained (blockGraph G S) (fun e => (w e : ℝ))
    rw [← hv,← heq]
    exact objective_le_phi _ _ T (supported_global_of_block G S T hT)

theorem ternary_extendRational {E F : Type*} [Fintype E] [DecidableEq F]
    (f : E ↪ F) (w : E → ℚ) (hw : ∀ e,w e ∈ ({-1,0,1} : Set ℚ)) :
    ∀ j, extendRational f w j ∈ ({-1,0,1} : Set ℚ) := by
  classical
  intro j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simpa [extendRational,f.injective.eq_iff] using hw i
  · have hz : extendRational f w j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [show f i ≠ j from fun he => hj ⟨i,he⟩]
    simp [hz]

theorem TernaryIrrationalWitness.of_iso (f : G ≃g H)
    (h : TernaryIrrationalWitness G) : TernaryIrrationalWitness H := by
  obtain ⟨w,hw,hi⟩ := h
  let wH : H.edgeSet → ℚ := fun e => w (f.mapEdgeSet.symm e)
  refine ⟨wH,fun e => hw _,?_⟩
  have he := phi_iso f (fun e => (wH e : ℝ))
  have hh : (fun e => (wH (f.mapEdgeSet e) : ℝ)) = (fun e => (w e : ℝ)) := by
    funext e
    change (w (f.mapEdgeSet.symm (f.mapEdgeSet e)) : ℝ) = (w e : ℝ)
    rw [Equiv.symm_apply_apply]
  rw [hh] at he
  rwa [← he]

theorem TernaryIrrationalWitness.of_induce (S : Finset V)
    (h : TernaryIrrationalWitness (G.induce (S : Set V))) : TernaryIrrationalWitness G := by
  obtain ⟨w,hw,hi⟩ := h
  let e := blockEdgeEquiv G S
  let wB : (blockGraph G S).edgeSet → ℚ := fun j => w (e.symm j)
  let f := subgraphEdgeEmbedding (blockGraph_le G S)
  refine ⟨extendRational f wB,ternary_extendRational f wB (fun j => hw _),?_⟩
  rw [phi_zeroExtension,phi_blockGraph_eq_induce G S]
  have hh : (fun j => (wB ((GraphBlockInduced.inducedBlockEmbedding G S).mapEdgeSet j) : ℝ)) =
      (fun j => (w j : ℝ)) := by
    funext j
    change (w (e.symm (e j)) : ℝ) = (w j : ℝ)
    rw [Equiv.symm_apply_apply]
  rwa [hh]

/-- An explicit integer-weight irrational obstruction survives every
induced embedding, with zeros on all other edges. -/
theorem TernaryIrrationalWitness.of_embedding (f : G ↪g H)
    (h : TernaryIrrationalWitness G) : TernaryIrrationalWitness H := by
  classical
  let S : Finset W := Finset.univ.image f
  let g : V → {w // w ∈ (S : Set W)} := fun v =>
    ⟨f v,Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩⟩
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
  exact (h.of_iso e).of_induce S

end

end UnifiedPSD.GraphRationalWitness
