import GraphGramCut
import GraphAllocation
import DiagonalCouplingMaximum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates of an actual supported correlation matrix on a book

The two `Bool` vertices are the hubs; the right summand indexes the leaves.
No Gram representation or orthonormal family is part of the input.  They are
constructed from positive semidefiniteness and the nonedges of the book.
The converse constructs the entire correlation matrix from two unit vectors.
-/

open scoped BigOperators
open Matrix

namespace UnifiedPSD.BookGraphCoordinates

open GraphAllocation GraphGramCut DiagonalCouplingSupport DiagonalCouplingMaximum

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev BookVertex (ι : Type*) := Bool ⊕ ι

def bookGraph : SimpleGraph (BookVertex ι) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro u v
    cases u <;> cases v <;> simp_all [ne_comm]
  loopless := by
    constructor
    intro u
    cases u <;> simp

def firstHub : BookVertex ι := .inl false
def secondHub : BookVertex ι := .inl true

def leafSet : Set (BookVertex ι) := Set.range Sum.inr

omit [Fintype ι] [DecidableEq ι] in
theorem leaf_mem (i : ι) : Sum.inr i ∈ (leafSet : Set (BookVertex ι)) :=
  ⟨i, rfl⟩

theorem gram_leaves_orthonormal
    (U : BookVertex ι → EuclideanSpace ℝ (BookVertex ι))
    (hU : SupportedCorrelation bookGraph (Matrix.gram ℝ U)) :
    Orthonormal ℝ (leafSet.domRestrict U) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.gram_apply] using hU.2.1 i.val
  · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    have hn : ¬ bookGraph.Adj i.val j.val := by
      rw [← ha, ← hb]
      simp [bookGraph]
    simpa [hij, Matrix.gram_apply] using hU.2.2 i.val j.val hv hn

/-- The actual PSD matrix determines two unit coordinate vectors in dimension
`number of leaves + 2`, with all edge entries preserved. -/
theorem coordinates_of_supported (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) :
    ∃ u v : BookVertex ι → ℝ,
      normSq u = 1 ∧ normSq v = 1 ∧
      R firstHub secondHub = ∑ k, u k * v k ∧
      (∀ i, R firstHub (.inr i) = u (.inr i)) ∧
      (∀ i, R secondHub (.inr i) = v (.inr i)) := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hnorm (w : BookVertex ι) : ‖U w‖ = 1 := by
    have hd := hR.2.1 w
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U w)]
  obtain ⟨b, hb⟩ := (gram_leaves_orthonormal U hR).exists_orthonormalBasis_extension_of_card_eq
      (show Module.finrank ℝ (EuclideanSpace ℝ (BookVertex ι)) =
        Fintype.card (BookVertex ι) by simp)
  let u : BookVertex ι → ℝ := b.repr (U firstHub)
  let v : BookVertex ι → ℝ := b.repr (U secondHub)
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normSq_one_iff_euclidean_unit]
    change ‖b.repr (U firstHub)‖ = 1
    simpa using hnorm firstHub
  · rw [normSq_one_iff_euclidean_unit]
    change ‖b.repr (U secondHub)‖ = 1
    simpa using hnorm secondHub
  · have hi := b.repr.inner_map_map (U firstHub) (U secondHub)
    change inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
      inner ℝ (U firstHub) (U secondHub) at hi
    rw [EuclideanSpace.inner_toLp_toLp] at hi
    simpa [Matrix.gram_apply, dotProduct, mul_comm] using hi.symm
  · intro i
    change inner ℝ (U firstHub) (U (.inr i)) = b.repr (U firstHub) (.inr i)
    rw [b.repr_apply_apply, hb _ (leaf_mem i), real_inner_comm]
  · intro i
    change inner ℝ (U secondHub) (U (.inr i)) = b.repr (U secondHub) (.inr i)
    rw [b.repr_apply_apply, hb _ (leaf_mem i), real_inner_comm]

def coordinateFamily (u v : BookVertex ι → ℝ) :
    BookVertex ι → EuclideanSpace ℝ (BookVertex ι)
  | .inl false => WithLp.toLp 2 u
  | .inl true => WithLp.toLp 2 v
  | .inr i => EuclideanSpace.single (.inr i) 1

def coordinateMatrix (u v : BookVertex ι → ℝ) :
    Matrix (BookVertex ι) (BookVertex ι) ℝ :=
  Matrix.gram ℝ (coordinateFamily u v)

/-- Conversely, any two unit coordinate vectors produce a supported book
correlation matrix, including when the book has no leaves. -/
theorem coordinateMatrix_supported (u v : BookVertex ι → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) :
    SupportedCorrelation bookGraph (coordinateMatrix u v) := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro w
    cases w with
    | inl k =>
      cases k with
      | false => simp [coordinateMatrix, coordinateFamily, Matrix.gram_apply,
          (normSq_one_iff_euclidean_unit u).mp hu]
      | true => simp [coordinateMatrix, coordinateFamily, Matrix.gram_apply,
          (normSq_one_iff_euclidean_unit v).mp hv]
    | inr i => simp [coordinateMatrix, coordinateFamily, Matrix.gram_apply]
  · intro w z hwz hnon
    cases w with
    | inl k => cases z with
      | inl l => exact False.elim (hnon (by simpa [bookGraph] using hwz))
      | inr j => exact False.elim (hnon (by trivial))
    | inr i => cases z with
      | inl l => exact False.elim (hnon (by trivial))
      | inr j =>
        have hij : i ≠ j := fun h => hwz (congrArg Sum.inr h)
        simp [coordinateMatrix, coordinateFamily, Matrix.gram_apply,
          EuclideanSpace.inner_single_left, hij]

theorem coordinateMatrix_hubs (u v : BookVertex ι → ℝ) :
    coordinateMatrix u v firstHub secondHub = ∑ k, u k * v k := by
  simp [coordinateMatrix, coordinateFamily, firstHub, secondHub, Matrix.gram_apply,
    EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]

theorem coordinateMatrix_first_leaf (u v : BookVertex ι → ℝ) (i : ι) :
    coordinateMatrix u v firstHub (.inr i) = u (.inr i) := by
  simp [coordinateMatrix, coordinateFamily, firstHub, Matrix.gram_apply,
    EuclideanSpace.inner_single_right]

theorem coordinateMatrix_second_leaf (u v : BookVertex ι → ℝ) (i : ι) :
    coordinateMatrix u v secondHub (.inr i) = v (.inr i) := by
  simp [coordinateMatrix, coordinateFamily, secondHub, Matrix.gram_apply,
    EuclideanSpace.inner_single_right]

end

end UnifiedPSD.BookGraphCoordinates
