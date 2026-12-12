import BookGraphCoordinates

/-!
# The exact book optimization reduction

Both directions start with the actual matrix domain.  The two additional
coordinates are the hub indices in `BookVertex`; their diagonal objective
coefficients are zero.  The two-coordinate maximizer is obtained from the
proved global support theorem, not supplied as an oracle hypothesis.
-/

open scoped BigOperators

namespace UnifiedPSD.BookGraphReduction

open GraphAllocation BookGraphCoordinates DiagonalCouplingSupport
  DiagonalCouplingMaximum

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def liftLeaf (a : ι → ℝ) : BookVertex ι → ℝ
  | .inl _ => 0
  | .inr i => a i

def bookObjective (a b : ι → ℝ) (c : ℝ)
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) : ℝ :=
  (∑ i, a i * (R firstHub (.inr i)) ^ 2) +
  (∑ i, b i * (R secondHub (.inr i)) ^ 2) +
    c * (R firstHub secondHub) ^ 2

theorem coordinate_objective (a b : ι → ℝ) (c : ℝ)
    (u v : BookVertex ι → ℝ) :
    bookObjective a b c (coordinateMatrix u v) =
      objective (liftLeaf a) (liftLeaf b) (fun _ => 1) c u v := by
  simp [bookObjective, coordinateMatrix_first_leaf, coordinateMatrix_second_leaf,
    coordinateMatrix_hubs, objective, diagonalValue, coupling, liftLeaf,
    Fintype.sum_sum_type, add_assoc]

/-- Every matrix value has an exactly equal value in the two-vector domain. -/
theorem coordinates_preserve_objective (a b : ι → ℝ) (c : ℝ)
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) :
    ∃ u v : BookVertex ι → ℝ,
      normSq u = 1 ∧ normSq v = 1 ∧
      bookObjective a b c R =
        objective (liftLeaf a) (liftLeaf b) (fun _ => 1) c u v := by
  obtain ⟨u, v, hu, hv, hc, ha, hb⟩ := coordinates_of_supported R hR
  refine ⟨u, v, hu, hv, ?_⟩
  simp [bookObjective, ha, hb, hc, objective, diagonalValue, coupling,
    liftLeaf, Fintype.sum_sum_type, add_assoc]

/-- The book maximum is attained by the matrix constructed from two vectors
whose combined support has at most two coordinates, for arbitrary signed
real edge weights and any finite number of leaves. -/
theorem exists_two_coordinate_book_maximum (a b : ι → ℝ) (c : ℝ) :
    ∃ u v : BookVertex ι → ℝ,
      normSq u = 1 ∧ normSq v = 1 ∧ (jointSupport u v).card ≤ 2 ∧
      SupportedCorrelation bookGraph (coordinateMatrix u v) ∧
      ∀ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
        SupportedCorrelation bookGraph R →
        bookObjective a b c R ≤ bookObjective a b c (coordinateMatrix u v) := by
  obtain ⟨u, v, hu, hv, hs, hm⟩ := exists_two_coordinate_maximum
    (liftLeaf a) (liftLeaf b) (fun _ => 1) c
  refine ⟨u, v, hu, hv, hs, coordinateMatrix_supported u v hu hv, ?_⟩
  intro R hR
  obtain ⟨x, y, hx, hy, he⟩ := coordinates_preserve_objective a b c R hR
  rw [he, coordinate_objective]
  exact hm x y hx hy

end

end UnifiedPSD.BookGraphReduction
