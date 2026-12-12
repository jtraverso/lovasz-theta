import HouseCycleBranch
import HouseTriangleBranch
import HouseSideBranch

/-! # Proposition C.2: the full six-weight finite-branch identity

All three branches are bounded from every feasible matrix. Each branch is
also attained by a supported house matrix. Thus the equality concerns the
actual graph optimum for arbitrary real signed weights.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphHouseBranches

open HouseWeightedObjectives HouseWeightedCoordinates HouseCoordinateMaximum HouseGramCoordinates
open HouseCycleBranch HouseTriangleBranch HouseSideBranch DiagonalCouplingSupport DiagonalCouplingMaximum
open GraphAllocation GraphGramCut GraphReciprocal GraphHouse

noncomputable section

def branchMaximum (w : Weights) : ℝ :=
  max (cycleMaximum w) (max (triangleValue w + max 0 w.d) (sideMaximum w))

theorem cycle_le_branch (w : Weights) : cycleMaximum w ≤ branchMaximum w := le_max_left _ _
theorem triangle_le_branch (w : Weights) : triangleValue w + max 0 w.d ≤ branchMaximum w :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem side_le_branch (w : Weights) : sideMaximum w ≤ branchMaximum w :=
  (le_max_right _ _).trans (le_max_right _ _)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual two-coordinate support splits into the three stated branches. -/
theorem sparse_coordinate_value_bound (w : Weights) (t : ℝ) (ht : |t| ≤ 1)
    (u v : Coord I → ℝ) (hu : normSq u = 1) (hv : normSq v = 1)
    (hcard : (jointSupport u v).card ≤ 2) : coordinateValue w t u v ≤ branchMaximum w := by
  by_cases hs : side ∈ jointSupport u v
  · by_cases hr : roof ∈ jointSupport u v
    · have hsub : ({side, roof} : Finset (Coord I)) ⊆ jointSupport u v := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      have he : ({side, roof} : Finset (Coord I)) = jointSupport u v :=
        Finset.eq_of_subset_of_card_le hsub (by simpa [side, roof] using hcard)
      have hz : ∀ i, u (some (some i)) = 0 ∧ v (some (some i)) = 0 := by
        intro i
        have hn : some (some i) ∉ jointSupport u v := by rw [← he]; simp [side, roof]
        simpa [jointSupport] using hn
      exact (side_roof_upper w t u v hu hv (fun i => (hz i).1) (fun i => (hz i).2)).trans
        ((sideValue_le_maximum w |t| (u side ^ 2) (v side ^ 2) (abs_nonneg t) ht
          (sq_nonneg _) (coordinate_sq_le_one u hu side) (sq_nonneg _)
          (coordinate_sq_le_one v hv side)).trans (side_le_branch w))
    · have hz : u roof = 0 ∧ v roof = 0 := by simpa [jointSupport] using hr
      exact (coordinate_without_roof w t ht u v hu hv hz.1 hz.2).trans (cycle_le_branch w)
  · have hz : u side = 0 ∧ v side = 0 := by simpa [jointSupport] using hs
    exact (coordinate_without_side w t ht u v hu hv hz.1 hz.2).trans (triangle_le_branch w)

/-- Global coordinate optimization supplies its own supported maximizer. -/
theorem coordinate_value_bound (w : Weights) (t : ℝ) (ht : |t| ≤ 1)
    (u v : Coord I → ℝ) (hu : normSq u = 1) (hv : normSq v = 1) :
    coordinateValue w t u v ≤ branchMaximum w := by
  obtain ⟨x, y, hx, hy, hcard, hm⟩ := exists_two_coordinate_maximum
    (weightedDiagonal (I := I) w.a w.alpha t) (weightedDiagonal w.b w.beta t) (couplingDiagonal t) w.c
  have hgain : coordinateValue w t u v ≤ coordinateValue w t x y := by
    simpa only [coordinateValue, add_comm] using add_le_add_left (hm u v hu hv) (w.d * t ^ 2)
  exact hgain.trans (sparse_coordinate_value_bound w t ht x y hx hy hcard)

/-- Upper bound for every original supported matrix, including parallel bottom vectors. -/
theorem score_le_branches (w : Weights) (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation house R) : score w R ≤ branchMaximum w := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hn (i : Fin 5) : ‖U i‖ = 1 := by
    have hd := hR.2.1 i
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U i)]
  have h02 : inner ℝ (U 0) (U 2) = 0 := hR.2.2 0 2 (by decide) (by decide)
  have h13 : inner ℝ (U 1) (U 3) = 0 := hR.2.2 1 3 (by decide) (by decide)
  have h24 : inner ℝ (U 2) (U 4) = 0 := hR.2.2 2 4 (by decide) (by decide)
  have h34 : inner ℝ (U 3) (U 4) = 0 := hR.2.2 3 4 (by decide) (by decide)
  have ht : |inner ℝ (U 2) (U 3)| ≤ 1 := by simpa [hn] using abs_real_inner_le_norm (U 2) (U 3)
  by_cases hnd : (inner ℝ (U 2) (U 3)) ^ 2 < 1
  · obtain ⟨u, v, hu, hv, h01, h03, h12, h04, h14⟩ :=
      coordinates_data (U 0) (U 1) (U 2) (U 3) (U 4) (hn 0) (hn 1) (hn 2) (hn 3) (hn 4)
        h02 h13 h24 h34 hnd
    have he : score w (Matrix.gram ℝ U) = coordinateValue w (inner ℝ (U 2) (U 3)) u v := by
      rw [coordinateValue_formula]
      simp only [score, Matrix.gram_apply]
      rw [h01, h03, h12, h04, h14]
      ring
    rw [he]
    exact coordinate_value_bound w (inner ℝ (U 2) (U 3)) ht u v hu hv
  · have he : (inner ℝ (U 2) (U 3)) ^ 2 = 1 := by
      nlinarith [abs_nonneg (inner ℝ (U 2) (U 3)), sq_abs (inner ℝ (U 2) (U 3))]
    have h03 := C4Gram.two_orthogonal_square_sum_le_one (U 3) (U 0) (U 2) (hn 3) (hn 0) (hn 2) h02
    have h12 := C4Gram.two_orthogonal_square_sum_le_one (U 2) (U 1) (U 3) (hn 2) (hn 1) (hn 3) h13
    have he' : (inner ℝ (U 3) (U 2)) ^ 2 = 1 := by
      calc
        (inner ℝ (U 3) (U 2)) ^ 2 = (inner ℝ (U 2) (U 3)) ^ 2 := by rw [real_inner_comm]
        _ = 1 := he
    rw [he] at h03
    rw [he'] at h12
    have hz03 : (inner ℝ (U 0) (U 3)) ^ 2 = 0 := by nlinarith [sq_nonneg (inner ℝ (U 0) (U 3))]
    have hz12 : (inner ℝ (U 1) (U 2)) ^ 2 = 0 := by nlinarith [sq_nonneg (inner ℝ (U 1) (U 2))]
    have htri := triangle_gram_bound w (U 0) (U 1) (U 4) (hn 0) (hn 1) (hn 4)
    have hbottom := bottom_bound w.d (inner ℝ (U 2) (U 3)) ht
    apply le_trans _ (triangle_le_branch w)
    simp only [score, Matrix.gram_apply, hz03, hz12, mul_zero, zero_add]
    linarith

/-- Proposition C.2 (C.4), for all six arbitrary real signed weights. -/
theorem finite_branch_identity (w : Weights) :
    value w = max (cycleMaximum w) (max (triangleValue w + max 0 w.d) (sideMaximum w)) := by
  apply le_antisymm
  · obtain ⟨R, hR, he⟩ := value_attained w
    rw [← he]
    exact score_le_branches w R hR
  · exact max_le (cycleMaximum_le_value w)
      (max_le (triangleBranch_le_value w) (sideMaximum_le_value w))

end

end UnifiedPSD.GraphHouseBranches
