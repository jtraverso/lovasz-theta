import GraphRationalityEmbedding
import GraphTriangle
import BookRationalOracle

/-!
# Rational squared-coordinate optimizers and their block composition

Rationality is required of the squared coordinates, not of a chosen Gram
matrix or square roots. The construction uses actual supported matrices
and the proved allocation identity.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalOptimizer

open GraphAllocation GraphRationality GraphRationalityEmbedding GraphRationalityInduced
open GraphRationalityAllocation GraphRationalityRestriction GraphBlockGraphs
open GraphBlockInduced GraphEmbeddingTransport GraphPoissonAllocation
open FiniteBlockDecomposition

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def RationalSquares (R : Matrix V V ℝ) : Prop :=
  ∀ u v, ∃ q : ℚ, R u v ^ 2 = (q : ℝ)

def RationalOptimizers (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ w : G.edgeSet → ℚ, ∃ R : Matrix V V ℝ,
    SupportedCorrelation G R ∧ RationalSquares R ∧
      objective G (fun e => (w e : ℝ)) R = phi G (fun e => (w e : ℝ))

omit [Fintype V] in
theorem rationalSquares_of_edges (R : Matrix V V ℝ) (hR : SupportedCorrelation G R)
    (hz : ∀ e : G.edgeSet, ∃ q : ℚ,
      (R (edgeLeft G e) (edgeRight G e)) ^ 2 = (q : ℝ)) : RationalSquares R := by
  intro u v
  by_cases huv : u = v
  · subst v
    exact ⟨1,by simp [hR.2.1]⟩
  · by_cases hadj : G.Adj u v
    · obtain ⟨q,hq⟩ := hz (GraphTriangle.edgeOfAdj G hadj)
      refine ⟨q,?_⟩
      change (R (GraphReciprocal.edgeLeft G (GraphTriangle.edgeOfAdj G hadj))
        (GraphReciprocal.edgeRight G (GraphTriangle.edgeOfAdj G hadj))) ^ 2 = (q : ℝ) at hq
      rwa [GraphTriangle.edgeOfAdj_value G R hR] at hq
    · exact ⟨0,by simp [hR.2.2 u v huv hadj]⟩

omit [DecidableEq V] in
theorem objective_rational (w : G.edgeSet → ℚ) (R : Matrix V V ℝ)
    (hR : RationalSquares R) : ∃ q : ℚ,
      objective G (fun e => (w e : ℝ)) R = (q : ℝ) := by
  choose z hz using fun e : G.edgeSet => hR (edgeLeft G e) (edgeRight G e)
  refine ⟨∑ e,w e * z e,?_⟩
  simp only [objective,hz,Rat.cast_sum,Rat.cast_mul]

omit [DecidableEq V] in
theorem RationalOptimizers.universallyRational (h : RationalOptimizers G) :
    UniversallyRational G := by
  intro w
  obtain ⟨R,_,hR,he⟩ := h w
  obtain ⟨q,hq⟩ := objective_rational w R hR
  exact ⟨q,he.symm.trans hq⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem RationalSquares.submatrix {R : Matrix W W ℝ} (hR : RationalSquares R)
    (f : V → W) : RationalSquares (R.submatrix f f) :=
  fun u v => hR (f u) (f v)

theorem rationalOptimizers_iso (f : G ≃g H) (hH : RationalOptimizers H) :
    RationalOptimizers G := by
  intro w
  let wH : H.edgeSet → ℚ := fun e => w (f.mapEdgeSet.symm e)
  obtain ⟨R,hR,hq,he⟩ := hH wH
  refine ⟨R.submatrix f f,supported_submatrix f.toEmbedding R hR,hq.submatrix f,?_⟩
  have hw : (fun e => (wH (f.mapEdgeSet e) : ℝ)) = (fun e => (w e : ℝ)) := by
    funext e
    change (w (f.mapEdgeSet.symm (f.mapEdgeSet e)) : ℝ) = (w e : ℝ)
    rw [Equiv.symm_apply_apply]
  have hp := objective_pullback f.toEmbedding f.mapEdgeSet.surjective
    (fun e => (wH e : ℝ)) R hR
  change objective G (fun e => (wH (f.mapEdgeSet e) : ℝ))
    (R.submatrix f f) = objective H (fun e => (wH e : ℝ)) R at hp
  rw [hw,he] at hp
  have hf := phi_iso f (fun e => (wH e : ℝ))
  rw [hw] at hf
  exact hp.trans hf.symm

omit [Fintype V] in
theorem RationalSquares.identityExtension (S : Finset V) (T : Matrix ↥S ↥S ℝ)
    (hT : RationalSquares T) : RationalSquares (identityExtension S T) := by
  intro u v
  rw [identityExtension_entry]
  split_ifs with hu hv huv
  · exact hT ⟨u,hu⟩ ⟨v,hv⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩

theorem rationalOptimizers_blockGraph (S : Finset V)
    (hS : RationalOptimizers (G.induce (S : Set V))) :
    RationalOptimizers (blockGraph G S) := by
  intro w
  let f := inducedBlockEmbedding G S
  obtain ⟨T,hT,hq,he⟩ := hS (fun e => w (f.mapEdgeSet e))
  let R := identityExtension S T
  have hR : SupportedCorrelation (blockGraph G S) R := identityExtension_supported G S T hT
  refine ⟨R,hR,hq.identityExtension S T,?_⟩
  have hh := objective_pullback f (inducedBlockEmbedding_edges_surjective G S)
    (fun e => (w e : ℝ)) R hR
  change objective (G.induce (S : Set V))
    (fun e => (w (f.mapEdgeSet e) : ℝ)) (R.submatrix Subtype.val Subtype.val) =
    objective (blockGraph G S) (fun e => (w e : ℝ)) R at hh
  have hres : R.submatrix Subtype.val Subtype.val = T := identityExtension_restrict S T
  rw [hres] at hh
  rw [← hh,he,phi_blockGraph_eq_induce G S]

omit [Fintype V] in
theorem RationalSquares.allocated {B : Type*} [Fintype B] [DecidableEq B]
    (R : B → Matrix V V ℝ) (hR : ∀ b, RationalSquares (R b))
    (choice : V → Option B) : RationalSquares (allocatedMatrix R choice) := by
  intro u v
  by_cases huv : u = v
  · exact ⟨1,by simp [allocatedMatrix,huv]⟩
  · cases hu : choice u <;> cases hv : choice v <;> simp only [allocatedMatrix,huv,hu,hv,ite_false]
    · exact ⟨0,by norm_num⟩
    · exact ⟨0,by norm_num⟩
    · exact ⟨0,by norm_num⟩
    · split_ifs
      · exact hR _ u v
      · exact ⟨0,by norm_num⟩

/-- Rational squared-coordinate maxima compose through the actual
finite block allocation, including arbitrary signs in the objective. -/
theorem rationalOptimizers_of_blocks
    (hblocks : ∀ B ∈ blocks G Finset.univ, RationalOptimizers (blockGraph G B)) :
    RationalOptimizers G := by
  classical
  intro w
  have hlocal : ∀ choice : V → Option (BlockIndex G), ∀ B : BlockIndex G,
      ∃ T : Matrix V V ℝ, SupportedCorrelation (blockGraph G B.val) T ∧
        RationalSquares T ∧
        objective (blockGraph G B.val)
          (fun e => (assignedRationalWeight G w choice B e : ℝ)) T =
        phi (blockGraph G B.val) (fun e => (assignedRationalWeight G w choice B e : ℝ)) := by
    intro choice B
    exact hblocks B.val B.property (assignedRationalWeight G w choice B)
  choose T hT hq he using hlocal
  let value : (V → Option (BlockIndex G)) → ℝ := fun choice =>
    ∑ B, objective (blockGraph G B.val)
      (fun e => (assignedRationalWeight G w choice B e : ℝ)) (T choice B)
  obtain ⟨best,_,hbest⟩ := Finset.exists_max_image Finset.univ value
    ⟨fun _ => none,Finset.mem_univ _⟩
  have hglobal := allocatedMatrix_supported G (T best)
    (fun B => supported_global_of_block G B.val (T best B) (hT best B)) best
  refine ⟨allocatedMatrix (T best) best,hglobal,RationalSquares.allocated _ (hq best) best,?_⟩
  apply (phi_eq_of_maximizer G _ _ hglobal ?_).symm
  intro M hM
  obtain ⟨R,hR,choice,hc⟩ := exists_dominating_allocation G
    (fun e => (w e : ℝ)) M hM
  have hlocalbound : ∑ B, objective (blockGraph G B.val)
      (assignedWeight G (fun e => (w e : ℝ)) choice B) (R B) ≤ value choice := by
    apply Finset.sum_le_sum
    intro B _
    rw [← cast_assignedRationalWeight,he]
    exact objective_le_phi _ _ (R B) (hR B)
  have hval : objective G (fun e => (w e : ℝ)) (allocatedMatrix (T best) best) = value best := by
    rw [allocated_objective_eq_sum G _ (T best) (hT best)]
    simp only [value,cast_assignedRationalWeight]
  rw [hval]
  exact hc.trans (hlocalbound.trans (hbest choice (Finset.mem_univ _)))

theorem rationalOptimizers_of_induced_blocks
    (hblocks : ∀ B ∈ blocks G Finset.univ, RationalOptimizers (G.induce (B : Set V))) :
    RationalOptimizers G :=
  rationalOptimizers_of_blocks (fun B hB => rationalOptimizers_blockGraph B (hblocks B hB))

theorem rationalOptimizers_book {ι : Type*} [Fintype ι] [DecidableEq ι] :
    RationalOptimizers (@BookGraphCoordinates.bookGraph ι) := by
  intro w
  obtain ⟨R,hR,z,q,hz,hv,hp⟩ := BookRationalOracle.rational_graph_maximum w
  refine ⟨R,hR,rationalSquares_of_edges R hR (fun e => ⟨z e,hz e⟩),hv.trans hp.symm⟩

end

end UnifiedPSD.GraphRationalOptimizer
