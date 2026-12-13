import HouseCertificate
import DiagonalCouplingMaximum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Global coordinate upper bound for the signed house objective

The diagonal-coupling maximum is reduced to its actual two-coordinate
maximizer. The roof-free and side-free cases are bounded directly; the
remaining case is controlled by the certified house sum of squares.
-/

open scoped BigOperators

namespace UnifiedPSD.HouseCoordinateMaximum

open HouseScalar HouseCertificate DiagonalCouplingSupport DiagonalCouplingMaximum

noncomputable section

theorem triangle_roof_scalar (a b c : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hc : c ^ 2 ≤ 1) (hdet : 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 ≤ 3 := by
  have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
  have hcle : |c| ≤ 1 := by nlinarith [abs_nonneg c]
  have hcross : 2 * a * b * c ≤ |c| * (a ^ 2 + b ^ 2) := by
    by_cases hc0 : 0 ≤ c
    · rw [abs_of_nonneg hc0]
      have h := mul_nonneg hc0 (sq_nonneg (a - b))
      nlinarith
    · rw [abs_of_nonpos (le_of_not_ge hc0)]
      have h := mul_nonneg (neg_nonneg.mpr (le_of_not_ge hc0)) (sq_nonneg (a + b))
      nlinarith
  by_cases hce : |c| = 1
  · have hcs : c ^ 2 = 1 := by nlinarith
    nlinarith
  · have hclt : |c| < 1 := lt_of_le_of_ne hcle hce
    have hm : a ^ 2 + b ^ 2 ≤ 1 + |c| := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (sub_pos.mpr hclt)
      nlinarith
    nlinarith [sq_nonneg (|c| - 1)]

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The roof-only branch is at most three in every ambient dimension. -/
theorem triangle_roof_upper (X Y Z : H) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    2 * (inner ℝ X Z) ^ 2 + 2 * (inner ℝ Y Z) ^ 2 - (inner ℝ X Y) ^ 2 ≤ 3 := by
  have hab (A B : H) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) : (inner ℝ A B) ^ 2 ≤ 1 := by
    have h : |inner ℝ A B| ≤ 1 := by simpa [hA, hB] using abs_real_inner_le_norm A B
    nlinarith [abs_nonneg (inner ℝ A B), sq_abs (inner ℝ A B)]
  have hd := (Matrix.posSemidef_gram ℝ (![X, Y, Z] : Fin 3 → H)).det_nonneg
  rw [Matrix.det_fin_three] at hd
  norm_num [Matrix.gram_apply, hx, hy, hz, real_inner_comm] at hd
  apply triangle_roof_scalar _ _ _ (hab X Z hx hz) (hab Y Z hy hz) (hab X Y hx hy)
  nlinarith

end Inner

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Coord (I : Type*) := Option (Option I)

def side : Coord I := none
def roof : Coord I := some none

def diagonal (t : ℝ) : Coord I → ℝ
  | none => 1 - t ^ 2
  | some none => 2
  | some (some _) => 0

def couplingDiagonal (t : ℝ) : Coord I → ℝ
  | none => -t
  | some _ => 1

def coordinateObjective (t : ℝ) (u v : Coord I → ℝ) : ℝ :=
  objective (diagonal t) (diagonal t) (couplingDiagonal t) (-1) u v

omit [DecidableEq I] in
theorem diagonalValue_formula (t : ℝ) (u : Coord I → ℝ) :
    diagonalValue (diagonal t) u = (1 - t ^ 2) * u side ^ 2 + 2 * u roof ^ 2 := by
  simp [diagonalValue, diagonal, Fintype.sum_option, side, roof, add_comm]

omit [DecidableEq I] in
theorem coordinateObjective_formula (t : ℝ) (u v : Coord I → ℝ) :
    coordinateObjective t u v = (1 - t ^ 2) * (u side ^ 2 + v side ^ 2) +
      2 * u roof ^ 2 + 2 * v roof ^ 2 - (coupling (couplingDiagonal t) u v) ^ 2 := by
  unfold coordinateObjective objective
  rw [diagonalValue_formula, diagonalValue_formula]
  ring

omit [DecidableEq I] in
theorem coordinate_sq_le_one (u : Coord I → ℝ) (hu : normSq u = 1) (i : Coord I) : u i ^ 2 ≤ 1 := by
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Coord I))) => sq_nonneg (u j))
    (Finset.mem_univ i)
  exact h.trans_eq hu

omit [DecidableEq I] in
theorem objective_without_roof (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) (hur : u roof = 0) (hvr : v roof = 0) :
    coordinateObjective t u v ≤ 2 := by
  rw [coordinateObjective_formula, hur, hvr]
  have hs := coordinate_sq_le_one u hu side
  have ht := coordinate_sq_le_one v hv side
  have hn := mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg (u side)) (sq_nonneg (v side)))
  nlinarith [sq_nonneg (coupling (couplingDiagonal t) u v)]

theorem objective_without_side (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) (hus : u side = 0) (hvs : v side = 0) :
    coordinateObjective t u v ≤ 3 := by
  let U : EuclideanSpace ℝ (Coord I) := WithLp.toLp 2 u
  let V : EuclideanSpace ℝ (Coord I) := WithLp.toLp 2 v
  let Z : EuclideanSpace ℝ (Coord I) := EuclideanSpace.single roof 1
  have hU : ‖U‖ = 1 := (normSq_one_iff_euclidean_unit u).mp hu
  have hV : ‖V‖ = 1 := (normSq_one_iff_euclidean_unit v).mp hv
  have hZ : ‖Z‖ = 1 := by simp [Z]
  have h := triangle_roof_upper U V Z hU hV hZ
  change u none = 0 at hus
  change v none = 0 at hvs
  have hc : coupling (couplingDiagonal t) u v = inner ℝ U V := by
    simp [coupling, couplingDiagonal, EuclideanSpace.inner_toLp_toLp, U, V,
      dotProduct, Fintype.sum_option, hus, hvs, mul_comm]
  rw [coordinateObjective_formula, hc]
  simpa [U, V, Z, side, hus, hvs, EuclideanSpace.inner_single_right] using h


omit [DecidableEq I] in
/-- On the side/roof plane the scalar SOS bounds every choice of signs. -/
theorem objective_side_roof (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1)
    (huz : ∀ i, u (some (some i)) = 0) (hvz : ∀ i, v (some (some i)) = 0) :
    coordinateObjective t u v ≤ houseV := by
  let p := u side ^ 2
  let q := v side ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hq0 : 0 ≤ q := sq_nonneg _
  have hp1 : p ≤ 1 := coordinate_sq_le_one u hu side
  have hq1 : q ≤ 1 := coordinate_sq_le_one v hv side
  have huroof : u roof ^ 2 = 1 - p := by
    have h := hu
    simp only [normSq, Fintype.sum_option, huz, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] at h
    change u side ^ 2 + u roof ^ 2 = 1 at h
    dsimp [p]
    linarith
  have hvroof : v roof ^ 2 = 1 - q := by
    have h := hv
    simp only [normSq, Fintype.sum_option, hvz, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] at h
    change v side ^ 2 + v roof ^ 2 = 1 at h
    dsimp [q]
    linarith
  let a := u side * v side * u roof * v roof
  have ha : a ^ 2 = p * q * (1 - p) * (1 - q) := by
    dsimp [a, p, q]
    rw [show 1 - u side ^ 2 = u roof ^ 2 from huroof.symm,
      show 1 - v side ^ 2 = v roof ^ 2 from hvroof.symm]
    ring
  have hB : houseB p q = |a| := by
    unfold houseB
    rw [← ha, Real.sqrt_sq_eq_abs]
  have hcross : t * a ≤ |t| * houseB p q := by
    simpa only [abs_mul, hB] using le_abs_self (t * a)
  have hcoupling : coupling (couplingDiagonal t) u v =
      -t * u side * v side + u roof * v roof := by
    simp [coupling, couplingDiagonal, Fintype.sum_option, huz, hvz, side, roof]
  have hcenter : (coupling (couplingDiagonal t) u v) ^ 2 =
      t ^ 2 * p * q + (1 - p) * (1 - q) - 2 * t * a := by
    rw [hcoupling, ← huroof, ← hvroof]
    dsimp [p, q, a]
    ring
  have hvalue : coordinateObjective t u v =
      3 - p * q - (p + q + p * q) * t ^ 2 + 2 * t * a := by
    rw [coordinateObjective_formula, huroof, hvroof, hcenter]
    change (1 - t ^ 2) * (p + q) + 2 * (1 - p) + 2 * (1 - q) -
      (t ^ 2 * p * q + (1 - p) * (1 - q) - 2 * t * a) = _
    ring
  have hupper : coordinateObjective t u v ≤ houseSide |t| p q := by
    rw [hvalue]
    unfold houseSide houseD
    rw [sq_abs]
    nlinarith
  exact hupper.trans (house_upper_from_sos |t| p q hp0 hp1 hq0 hq1)

/-- Every actual two-coordinate maximizer lies in one of the three branches. -/
theorem sparse_coordinate_upper (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) (hcard : (jointSupport u v).card ≤ 2) :
    coordinateObjective t u v ≤ houseV := by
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
        have hnot : some (some i) ∉ jointSupport u v := by rw [← he]; simp [side, roof]
        simpa [jointSupport] using hnot
      exact objective_side_roof t u v hu hv (fun i => (hz i).1) (fun i => (hz i).2)
    · have hz : u roof = 0 ∧ v roof = 0 := by simpa [jointSupport] using hr
      exact (objective_without_roof t u v hu hv hz.1 hz.2).trans (by linarith [houseV_gt_three])
  · have hz : u side = 0 ∧ v side = 0 := by simpa [jointSupport] using hs
    exact (objective_without_side t u v hu hv hz.1 hz.2).trans houseV_gt_three.le

/-- Full coordinate maximum, with no support assumption on the supplied vectors. -/
theorem coordinate_upper (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) : coordinateObjective t u v ≤ houseV := by
  obtain ⟨x, y, hx, hy, hcard, hmax⟩ := exists_two_coordinate_maximum
    (diagonal (I := I) t) (diagonal t) (couplingDiagonal t) (-1)
  exact (hmax u v hu hv).trans (sparse_coordinate_upper t x y hx hy hcard)

end

end UnifiedPSD.HouseCoordinateMaximum
