import BookDirectMatrix
import BookStructure
import GraphRationalityExtension
import GraphSelectedValue

/-! # Concrete optimization of every selected subset of an actual book

All ambient vertex labels are used as leaf slots. The induced selected graph
is embedded into this padded book, and every other weight is zero. The
numerical output consists only of rational values and squared entries.
-/

open scoped BigOperators
namespace UnifiedPSD.BookPaddedOptimizer
open BookGraphCoordinates BookEdges BookRationalOracle BookGraphReduction
open GraphAllocation GraphRationality GraphRationalityRestriction
open GraphRationalityExtension GraphRationalityInduced GraphBlockInduced
open GraphBlockGraphs GraphEmbeddingTransport GraphSelectedValue
open GraphRationalityAllocation ChordalBookStructure EdgeLawTransport

variable {n : ℕ}

def vertex (a b v : Fin n) : BookVertex (Fin n) :=
  if v = a then .inl false else if v = b then .inl true else .inr v

theorem vertex_injective (a b : Fin n) : Function.Injective (vertex a b) := by
  intro u v h
  by_cases hua : u = a <;> by_cases hub : u = b <;>
    by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all [vertex]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def inclusion (S : Finset (Fin n)) : G.induce (S : Set (Fin n)) ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by intro u v; rfl

def selectedEmbedding {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    G.induce (S : Set (Fin n)) ↪g (bookGraph : SimpleGraph (BookVertex (Fin n))) where
  toFun v := vertex a b v.val
  inj' := fun _ _ h => Subtype.ext (vertex_injective a b h)
  map_rel_iff' := by
    intro u v
    change bookGraph.Adj (vertex a b u.val) (vertex a b v.val) ↔ G.Adj u.val v.val
    rw [hbook.adj_iff u.val (hSB u.property) v.val (hSB v.property)]
    have hab := hbook.hubs_ne
    by_cases hua : u.val = a <;> by_cases hub : u.val = b <;>
      by_cases hva : v.val = a <;> by_cases hvb : v.val = b <;>
      simp_all [vertex,bookGraph]
    all_goals aesop

def sourceWeight (w : G.edgeSet → ℚ) (S : Finset (Fin n)) :
    (G.induce (S : Set (Fin n))).edgeSet → ℚ :=
  fun e => w ((inclusion G S).mapEdgeSet e)

def pushedWeight (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (@bookGraph (Fin n)).edgeSet → ℚ :=
  extendRational (selectedEmbedding G hbook S hSB).mapEdgeSet (sourceWeight G w S)

def solve (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) : BookDirect.Output n :=
  BookDirect.output
    (fun i => pushedWeight G w hbook S hSB (edgeLabel (some (.inl i))))
    (fun i => pushedWeight G w hbook S hSB (edgeLabel (some (.inr i))))
    (pushedWeight G w hbook S hSB (edgeLabel none))

def value (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) : ℚ :=
  (solve G w hbook S hSB).value

def squaredMatrix (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    Matrix (Fin n) (Fin n) ℚ := fun u v =>
  if u ∈ S then if v ∈ S then
    BookDirectMatrix.squaredMatrix (solve G w hbook S hSB) (vertex a b u) (vertex a b v)
    else 0 else if u = v then 1 else 0

theorem selectedValue_eq_induced (w : G.edgeSet → ℚ) (S : Finset (Fin n)) :
    selectedValue G (fun e => (w e : ℝ)) S =
      phi (G.induce (S : Set (Fin n))) (fun e => (sourceWeight G w S e : ℝ)) := by
  rw [selectedValue,phi_blockGraph_eq_induce]
  rfl

theorem identityExtension_objective (w : G.edgeSet → ℚ) (S : Finset (Fin n))
    (T : Matrix ↥S ↥S ℝ) (hT : SupportedCorrelation (G.induce (S : Set (Fin n))) T) :
    objective G (fun e => (w e : ℝ)) (identityExtension S T) =
      objective (G.induce (S : Set (Fin n))) (fun e => (sourceWeight G w S e : ℝ)) T := by
  have hU := identityExtension_supported G S T hT
  rw [objective_restrict_of_supported G (blockGraph_le G S) _ hU]
  have hh := objective_pullback (inducedBlockEmbedding G S)
    (inducedBlockEmbedding_edges_surjective G S)
    (selectedWeight G (fun e => (w e : ℝ)) S) (identityExtension S T) hU
  change objective (G.induce (S : Set (Fin n)))
    (fun e => (sourceWeight G w S e : ℝ))
    ((identityExtension S T).submatrix Subtype.val Subtype.val) = _ at hh
  refine hh.symm.trans ?_
  congr 1
  ext u v
  exact identityExtension_on_subtype S T u v

theorem solve_correct (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ∃ R : Matrix (BookVertex (Fin n)) (BookVertex (Fin n)) ℝ,
      SupportedCorrelation bookGraph R ∧
      (∀ u v,R u v ^ 2 =
        (BookDirectMatrix.squaredMatrix (solve G w hbook S hSB) u v : ℝ)) ∧
      objective bookGraph (fun e => (pushedWeight G w hbook S hSB e : ℝ)) R =
        (value G w hbook S hSB : ℝ) ∧
      phi bookGraph (fun e => (pushedWeight G w hbook S hSB e : ℝ)) =
        (value G w hbook S hSB : ℝ) := by
  let q := pushedWeight G w hbook S hSB
  obtain ⟨R,hR,hz,hval,hmax⟩ := BookDirect.output_correct
    (fun i => q (edgeLabel (some (.inl i))))
    (fun i => q (edgeLabel (some (.inr i)))) (q (edgeLabel none))
  have hvalue : objective bookGraph (fun e => (q e : ℝ)) R =
      (value G w hbook S hSB : ℝ) := by
    rw [objective_eq_bookObjective _ R hR]
    exact hval
  refine ⟨R,hR,?_,hvalue,?_⟩
  · intro u v
    exact BookDirectMatrix.squaredMatrix_correct _ R hR hz u v
  · rw [← hvalue]
    apply phi_eq_of_maximizer bookGraph _ R hR
    intro T hT
    rw [objective_eq_bookObjective _ T hT,objective_eq_bookObjective _ R hR,hval]
    exact hmax T hT

theorem value_eq_selectedValue (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (value G w hbook S hSB : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  obtain ⟨_,_,_,_,hphi⟩ := solve_correct G w hbook S hSB
  rw [selectedValue_eq_induced]
  rw [← hphi]
  have hp := cast_extendRational (selectedEmbedding G hbook S hSB).mapEdgeSet
    (sourceWeight G w S)
  change (fun e => (pushedWeight G w hbook S hSB e : ℝ)) = _ at hp
  rw [hp]
  exact phi_embedding_extend (selectedEmbedding G hbook S hSB)
    (fun e => (sourceWeight G w S e : ℝ))

/-- Full graph-local output contract: only the rational matrix is computed;
the supported real correlation matrix is a correctness witness. -/
theorem localOutput_correct (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation (blockGraph G S) R ∧
      (∀ u v,R u v ^ 2 = (squaredMatrix G w hbook S hSB u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (value G w hbook S hSB : ℝ) := by
  obtain ⟨R,hR,hz,hval,_⟩ := solve_correct G w hbook S hSB
  let f := selectedEmbedding G hbook S hSB
  let T := R.submatrix f f
  have hT : SupportedCorrelation (G.induce (S : Set (Fin n))) T :=
    supported_submatrix f R hR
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

end UnifiedPSD.BookPaddedOptimizer
