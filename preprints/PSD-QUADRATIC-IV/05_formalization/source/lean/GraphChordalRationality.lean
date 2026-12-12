import BookGraphIsomorphism
import ChordalBookStructure
import GraphRationalOptimizer
import GraphRationalWitness

/-! # The four exact rationality conditions on finite chordal graphs -/

namespace UnifiedPSD.GraphChordalRationality

open GraphRationality GraphRationalityEmbedding GraphRationalityInduced
open GraphRationalOptimizer ChordalBookStructure ChordalForbidden
open BookGraphIsomorphism FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def BookBlocks (G : SimpleGraph V) : Prop :=
  ∀ B ∈ blocks G Finset.univ, ∃ a b, BookOn G B a b

theorem universallyRational_noK4 (h : UniversallyRational G) : NoK4 G := by
  rintro ⟨e⟩
  exact GraphK4Rationality.not_universallyRational (universallyRational_embedding e h)

theorem universallyRational_noGem (h : UniversallyRational G) : NoGem G := by
  rintro ⟨e⟩
  exact GraphGemRationality.not_universallyRational (universallyRational_embedding e h)

omit [DecidableRel G.Adj] in
theorem bookBlocks_of_forbidden (hch : G.IsChordal) (hK : NoK4 G) (hGem : NoGem G) :
    BookBlocks G := by
  intro B hB
  have hb := mem_blocks_iff.mp hB
  exact irreducible_isBook hch hK hGem B hb.2.2.1 hb.2.1

/-- Every rational objective has an actual optimum with all squared
edge coordinates rational when the graph blocks are books. -/
theorem rationalOptimizers_of_bookBlocks (h : BookBlocks G) : RationalOptimizers G := by
  classical
  apply rationalOptimizers_of_induced_blocks
  intro B hB
  obtain ⟨a,b,hbook⟩ := h B hB
  exact rationalOptimizers_iso (bookIso hbook).symm rationalOptimizers_book

theorem universallyRational_iff_bookBlocks (hch : G.IsChordal) :
    UniversallyRational G ↔ BookBlocks G :=
  ⟨fun h => bookBlocks_of_forbidden hch (universallyRational_noK4 h) (universallyRational_noGem h),
    fun h => (rationalOptimizers_of_bookBlocks h).universallyRational⟩

theorem universallyRational_iff_forbidden (hch : G.IsChordal) :
    UniversallyRational G ↔ NoK4 G ∧ NoGem G := by
  constructor
  · exact fun h => ⟨universallyRational_noK4 h,universallyRational_noGem h⟩
  · rintro ⟨hK,hGem⟩
    exact (rationalOptimizers_of_bookBlocks (bookBlocks_of_forbidden hch hK hGem)).universallyRational

theorem universallyRational_iff_rationalOptimizers (hch : G.IsChordal) :
    UniversallyRational G ↔ RationalOptimizers G :=
  ⟨fun h => rationalOptimizers_of_bookBlocks ((universallyRational_iff_bookBlocks hch).mp h),
    RationalOptimizers.universallyRational⟩

/-- Theorem 3.5: the four manuscript conditions, using the ordinary
cycle-and-chord predicate and the usual maximal induced blocks. -/
theorem chordal_four_conditions (hch : G.IsChordal) :
    (UniversallyRational G ↔ RationalOptimizers G) ∧
    (UniversallyRational G ↔ BookBlocks G) ∧
    (UniversallyRational G ↔ NoK4 G ∧ NoGem G) :=
  ⟨universallyRational_iff_rationalOptimizers hch,
    universallyRational_iff_bookBlocks hch,universallyRational_iff_forbidden hch⟩

open GraphRationalWitness

theorem k4_ternary_witness : TernaryIrrationalWitness GraphK4Rationality.complete := by
  refine ⟨GraphK4Rationality.weight,GraphK4Rationality.weight_range,?_⟩
  rw [GraphK4Rationality.phi_integer_witness]
  simpa using irrational_sqrt_two.ratCast_add (1 : ℚ)

theorem gem_ternary_witness : TernaryIrrationalWitness GraphGemRationality.gem := by
  refine ⟨GraphGemRationality.weight,GraphGemRationality.weight_range,?_⟩
  obtain ⟨r,hr,_⟩ := GemPositiveRoot.gemP_existsUnique_nonneg_root
  rw [GraphGemRationality.phi_integer_witness r hr.1 hr.2]
  exact GemPositiveRoot.gemH_irrational_of_nonneg_root r hr.1 hr.2

/-- Failure of the positive classification is already witnessed by
weights in {-1,0,1}, after actual zero extension from an induced obstruction. -/
theorem ternary_irrational_of_not_bookBlocks (hch : G.IsChordal) (h : ¬ BookBlocks G) :
    TernaryIrrationalWitness G := by
  by_cases hK : NoK4 G
  · have hGem : ¬ NoGem G := fun hh => h (bookBlocks_of_forbidden hch hK hh)
    obtain ⟨e⟩ : Nonempty (GraphGemRationality.gem ↪g G) := not_not.mp hGem
    exact gem_ternary_witness.of_embedding e
  · obtain ⟨e⟩ : Nonempty (GraphK4Rationality.complete ↪g G) := not_not.mp hK
    exact k4_ternary_witness.of_embedding e

end

end UnifiedPSD.GraphChordalRationality
