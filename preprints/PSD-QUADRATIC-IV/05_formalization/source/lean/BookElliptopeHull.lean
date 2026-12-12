import BookPairImages
import FiniteConvexUnion
import Mathlib.Analysis.LocallyConvex.Separation

/-! Exact affine elliptope hull for the actual quadratic image of a book. -/

open scoped BigOperators
namespace UnifiedPSD.BookElliptopeHull
open BookPairImages BookGraphCoordinates BookGraphReduction BookRationalOracle BookPoisson
  FiniteCoordinatePairs TrianglePlanarHull PlaneUnit GraphAllocation GraphRationality

noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def candidateHull : Set (EdgeVector (ι := ι)) := convexHull ℝ (⋃ P : Pair (ι := ι), component P)

theorem candidateHull_compact : IsCompact (candidateHull (ι := ι)) :=
  FiniteConvexUnion.isCompact_hull_union (component (ι := ι)) component_nonempty component_convex component_compact

theorem functional_expansion (f : StrongDual ℝ (EdgeVector (ι := ι))) (z : EdgeVector (ι := ι)) :
    f z = ∑ e, f (Pi.single e 1) * z e := by
  have he : z = ∑ e : BookEdge ι, z e • Pi.single e 1 := by
    ext e
    simp [Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

theorem functional_raw (f : StrongDual ℝ (EdgeVector (ι := ι)))
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) :
    f (rawSquares R) =
      bookObjective (fun k => f (Pi.single (some (.inl k)) 1))
        (fun k => f (Pi.single (some (.inr k)) 1)) (f (Pi.single none 1)) R := by
  rw [functional_expansion]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, rawSquares, bookObjective]
  ring

omit [Fintype ι] in
theorem lift_restrict (i j : Coordinate (ι := ι)) (hij : i ≠ j) (u : Coordinate → ℝ)
    (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    liftPair i j (restrictPair i j u) = u := by
  ext k
  by_cases hi : k = i
  · subst k; simp [liftPair, restrictPair]
  · by_cases hj : k = j
    · subst k; simp [liftPair, restrictPair, hij.symm]
    · simp [liftPair, hi, hj, hu k hi hj]

theorem exists_dominating_component (f : StrongDual ℝ (EdgeVector (ι := ι)))
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) (hR : SupportedCorrelation bookGraph R) :
    ∃ P : Pair (ι := ι), ∃ z ∈ component P, f (rawSquares R) ≤ f z := by
  obtain ⟨u, v, hu, hv, hs, _, hm⟩ := exists_two_coordinate_book_maximum
    (fun k => f (Pi.single (some (.inl k)) 1))
    (fun k => f (Pi.single (some (.inr k)) 1)) (f (Pi.single none 1))
  obtain ⟨i, j, hij, hui, hvi⟩ : ∃ i j : Coordinate (ι := ι), coordinateIndex i < coordinateIndex j ∧
      (∀ k, k ≠ i → k ≠ j → u k = 0) ∧ (∀ k, k ≠ i → k ≠ j → v k = 0) := by
    obtain ⟨i, j, hij, hui, hvi⟩ := exists_pair_cover u v (by simp [BookVertex]) hs
    rcases lt_or_gt_of_ne ((coordinateIndex (ι := ι)).injective.ne hij) with hij | hji
    · exact ⟨i, j, hij, hui, hvi⟩
    · exact ⟨j, i, hji, fun k hkj hki => hui k hki hkj, fun k hkj hki => hvi k hki hkj⟩
  have hne : i ≠ j := fun he => hij.ne (congrArg coordinateIndex he)
  let P : Pair (ι := ι) := ⟨(i, j), hij⟩
  let U := restrictPair i j u
  let V := restrictPair i j v
  have hU : PlaneUnit.Unit U := (restrictPair_norm i j hne u hui).symm.trans hu
  have hV : PlaneUnit.Unit V := (restrictPair_norm i j hne v hvi).symm.trans hv
  let p := triple (1, 0) (double U) (double V)
  have hp : p ∈ elliptope := planar_subset ⟨(1, 0), double U, double V,
    by norm_num [PlaneUnit.Unit], double_unit U hU, double_unit V hV, rfl⟩
  have he : pairImage i j p = rawSquares (coordinateMatrix u v) := by
    rw [pairImage_double i j hne U V hU hV, lift_restrict i j hne u hui,
      lift_restrict i j hne v hvi]
  refine ⟨P, rawSquares (coordinateMatrix u v), ⟨p, hp, he⟩, ?_⟩
  rw [functional_raw, functional_raw]
  exact hm R hR

theorem raw_subset_candidateHull : rawImage (ι := ι) ⊆ candidateHull := by
  rintro z ⟨R, hR, rfl⟩
  by_contra hnot
  obtain ⟨f, c, hsep, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) candidateHull_compact.isClosed hnot
  obtain ⟨P, z, hz, hle⟩ := exists_dominating_component f R hR
  have hzH : z ∈ candidateHull := subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨P, hz⟩)
  exact (not_lt_of_ge hle) (lt_trans (hsep z hzH) hgt)

/-- Equation (3.6), with the full PSD domain and all affine elliptope points. -/
theorem convexImage_eq_elliptope_hull :
    convexImage (ι := ι) = convexHull ℝ (⋃ P : Pair (ι := ι), component P) := by
  apply Set.Subset.antisymm
  · exact convexHull_min raw_subset_candidateHull (convex_convexHull ℝ _)
  · apply convexHull_min
    · intro z hz
      obtain ⟨P, hp⟩ := Set.mem_iUnion.mp hz
      exact component_subset_convexImage P hp
    · exact convex_convexHull ℝ _

theorem convexImage_compact : IsCompact (convexImage (ι := ι)) := by
  rw [convexImage_eq_elliptope_hull]
  exact candidateHull_compact

def pairIndexEquiv : Pair (ι := ι) ≃
    {p : Fin (Fintype.card (BookVertex ι)) × Fin (Fintype.card (BookVertex ι)) // p.1 < p.2} where
  toFun P := ⟨(coordinateIndex P.val.1, coordinateIndex P.val.2), P.property⟩
  invFun P := ⟨(coordinateIndex.symm P.val.1, coordinateIndex.symm P.val.2), by simpa using P.property⟩
  left_inv P := by apply Subtype.ext; simp
  right_inv P := by apply Subtype.ext; simp

omit [LinearOrder ι] in
theorem number_of_pairs : Fintype.card (Pair (ι := ι)) = (Fintype.card ι + 2).choose 2 := by
  rw [Fintype.card_congr pairIndexEquiv]
  simpa [Fintype.card_subtype, BookVertex, Nat.add_comm] using
    (Fintype.card_product_filter_lt (α := Fin (Fintype.card (BookVertex ι))))

end
end UnifiedPSD.BookElliptopeHull
