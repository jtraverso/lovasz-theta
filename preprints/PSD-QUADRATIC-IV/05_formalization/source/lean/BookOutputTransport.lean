import BookPaddedOptimizer

/-! # Transport of any computed optimal squared book output

The selected-book embedding does not depend on the rule used to break
ties between maximizing coordinate pairs. Real matrices are proof witnesses.
-/

namespace UnifiedPSD.BookOutputTransport
open BookGraphCoordinates BookEdges BookRationalOracle BookGraphReduction
open GraphAllocation GraphRationality GraphRationalityRestriction
open GraphRationalityExtension GraphRationalityInduced GraphBlockInduced
open GraphBlockGraphs GraphEmbeddingTransport GraphSelectedValue
open GraphRationalityAllocation ChordalBookStructure EdgeLawTransport BookPaddedOptimizer

def squaredMatrix {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) (o : BookDirect.Output n) :
    Matrix (Fin n) (Fin n) ℚ := fun u v =>
  if u ∈ S then if v ∈ S then
    BookDirectMatrix.squaredMatrix o (vertex a b u) (vertex a b v)
    else 0 else if u = v then 1 else 0

theorem localOutput_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B)
    (o : BookDirect.Output n) (R : Matrix (BookVertex (Fin n)) (BookVertex (Fin n)) ℝ)
    (hR : SupportedCorrelation bookGraph R)
    (hz : ∀ u v,R u v^2 = (BookDirectMatrix.squaredMatrix o u v : ℝ))
    (hval : objective bookGraph (fun e => (pushedWeight G w hbook S hSB e : ℝ)) R = (o.value : ℝ)) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (blockGraph G S) T ∧
      (∀ u v,T u v^2 = (squaredMatrix a b S o u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) T = (o.value : ℝ) := by
  let f := selectedEmbedding G hbook S hSB
  let T := R.submatrix f f
  have hT : SupportedCorrelation (G.induce (S : Set (Fin n))) T := supported_submatrix f R hR
  refine ⟨identityExtension S T,identityExtension_supported G S T hT,?_,?_⟩
  · intro u v
    rw [identityExtension_entry]
    unfold squaredMatrix
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp only [hu,hv,dite_true,ite_true]
        exact hz (vertex a b u) (vertex a b v)
      · simp only [hu,hv,dite_true,dite_false,ite_true,ite_false]
        norm_num
    · simp only [hu,dite_false,ite_false]
      split_ifs <;> norm_num
  · rw [identityExtension_objective G w S T hT]
    change objective (G.induce (S : Set (Fin n)))
      (fun e => (sourceWeight G w S e : ℝ)) (R.submatrix f f) = _
    rw [← objective_extend_embedding f (fun e => (sourceWeight G w S e : ℝ)) R hR]
    have hp := cast_extendRational f.mapEdgeSet (sourceWeight G w S)
    change (fun e => (pushedWeight G w hbook S hSB e : ℝ)) = _ at hp
    rw [← hp]
    exact hval

end UnifiedPSD.BookOutputTransport
