import UnifiedPSD.GemAlgebra
import Mathlib.NumberTheory.Real.Irrational

/-!
# Exact scalar certificate for the signed house witness

This additive file checks the scalar optimization and explicit coordinate
arithmetic for weights `(w14,w23,w34,w12,w15,w25) = (1,1,0,-1,2,2)`.
It does not assert the graph-to-scalar reduction H7 or identify a graph
optimum. Those structural steps remain in the accompanying prose proof.
-/

namespace UnifiedPSD.HouseScalar

noncomputable def houseH : ℝ := Real.sqrt 2
noncomputable def houseY : ℝ := (3 * houseH - 4) / 2
noncomputable def houseT : ℝ := houseH - 1
noncomputable def houseV : ℝ := 20 - 12 * houseH

noncomputable def houseDiagonal (z : ℝ) : ℝ :=
  3 + z * (1 - 4 * z) / (2 + z)

noncomputable def houseRational (p q : ℝ) : ℝ :=
  3 + p * q * (1 - 2 * (p + q)) / (p + q + p * q)

noncomputable def houseD (p q : ℝ) : ℝ := p + q + p * q

noncomputable def houseB (p q : ℝ) : ℝ :=
  Real.sqrt (p * q * (1 - p) * (1 - q))

noncomputable def houseSide (t p q : ℝ) : ℝ :=
  3 - p * q - houseD p q * t ^ 2 + 2 * houseB p q * t

theorem houseH_sq : houseH ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

theorem houseH_bounds : (4 : ℝ) / 3 < houseH ∧ houseH < 17 / 12 := by
  have hn : 0 ≤ houseH := Real.sqrt_nonneg 2
  have hs := houseH_sq
  constructor <;> nlinarith

theorem houseY_bounds : 0 < houseY ∧ houseY < 1 := by
  obtain ⟨hlo, hhi⟩ := houseH_bounds
  unfold houseY
  constructor <;> linarith

theorem houseT_bounds : 0 < houseT ∧ houseT < 1 := by
  obtain ⟨hlo, hhi⟩ := houseH_bounds
  unfold houseT
  constructor <;> linarith

theorem houseV_gt_three : 3 < houseV := by
  have hh := houseH_bounds.2
  unfold houseV
  linarith

theorem houseV_irrational : Irrational houseV := by
  have hi := (irrational_sqrt_two.intCast_mul (m := 12) (by norm_num)).intCast_sub 20
  simpa [houseV, houseH] using hi

/-- Exact gap for every nonnegative one-variable parameter. -/
theorem house_gap_identity (z : ℝ) (hz : 0 ≤ z) :
    17 - 12 * houseH - z * (1 - 4 * z) / (2 + z) =
      4 * (z - houseY) ^ 2 / (2 + z) := by
  have hd : 2 + z ≠ 0 := by linarith
  unfold houseY
  field_simp
  nlinarith [houseH_sq]

theorem houseDiagonal_le (z : ℝ) (hz : 0 ≤ z) : houseDiagonal z ≤ houseV := by
  have hi := house_gap_identity z hz
  have hn : 0 ≤ 4 * (z - houseY) ^ 2 / (2 + z) := by positivity
  unfold houseDiagonal houseV
  linarith

theorem houseDiagonal_witness : houseDiagonal houseY = houseV := by
  have hi := house_gap_identity houseY houseY_bounds.1.le
  simp at hi
  unfold houseDiagonal houseV
  linarith

/-- The loss from increasing the sum while fixing the product is nonnegative. -/
theorem house_fixed_product_gap_identity (p q z : ℝ)
    (hz : 0 ≤ z) (hzsq : z ^ 2 = p * q) (hd : 0 < p + q + p * q) :
    houseDiagonal z - houseRational p q =
      z * (1 + 2 * z ^ 2) * (p + q - 2 * z) /
        ((2 + z) * (p + q + p * q)) := by
  have hd0 : p + q + p * q ≠ 0 := ne_of_gt hd
  have hz0 : 2 + z ≠ 0 := by linarith
  have hdz : p + q + z ^ 2 ≠ 0 := by rwa [hzsq]
  unfold houseDiagonal houseRational
  simp only [← hzsq]
  field_simp
  ring

theorem houseRational_le_diagonal (p q z : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hzsq : z ^ 2 = p * q) (hd : 0 < p + q + p * q) :
    houseRational p q ≤ houseDiagonal z := by
  have hs : 2 * z ≤ p + q :=
    UnifiedPSD.GemAlgebra.gem_pair_sum_lower p q z hp hq hz hzsq.le
  have hg := house_fixed_product_gap_identity p q z hz hzsq hd
  have hn : 0 ≤ z * (1 + 2 * z ^ 2) * (p + q - 2 * z) /
      ((2 + z) * (p + q + p * q)) := by positivity
  linarith

/-- Global rational upper certificate; upper bounds p,q ≤ 1 are not needed. -/
theorem houseRational_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < p + q + p * q) : houseRational p q ≤ houseV := by
  let z := Real.sqrt (p * q)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = p * q := Real.sq_sqrt (mul_nonneg hp hq)
  exact (houseRational_le_diagonal p q z hp hq hz hzsq hd).trans
    (houseDiagonal_le z hz)

theorem houseB_sq (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseB p q ^ 2 = p * q * (1 - p) * (1 - q) := by
  unfold houseB
  apply Real.sq_sqrt
  positivity

/-- Completion of the square before eliminating the base correlation. -/
theorem house_quadratic_gap_identity (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : 0 < houseD p q) :
    houseRational p q - houseSide t p q =
      (houseD p q * t - houseB p q) ^ 2 / houseD p q := by
  have hbsq := houseB_sq p q hp0 hp1 hq0 hq1
  have hd0 : houseD p q ≠ 0 := ne_of_gt hd
  unfold houseRational houseSide
  change 3 + p * q * (1 - 2 * (p + q)) / houseD p q -
      (3 - p * q - houseD p q * t ^ 2 + 2 * houseB p q * t) = _
  field_simp
  dsimp [houseD] at *
  nlinarith only [hbsq]

/-- A bound for every real t, stronger than the interval needed in H7. -/
theorem houseSide_le_of_pos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : 0 < houseD p q) : houseSide t p q ≤ houseV := by
  have hg := house_quadratic_gap_identity t p q hp0 hp1 hq0 hq1 hd
  have hn : 0 ≤ (houseD p q * t - houseB p q) ^ 2 / houseD p q := by positivity
  have hu := houseRational_le p q hp0 hq0 hd
  linarith

/-- Includes the degenerate p=q=0 case without a denominator assumption. -/
theorem houseSide_le (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseSide t p q ≤ houseV := by
  by_cases hd : 0 < houseD p q
  · exact houseSide_le_of_pos t p q hp0 hp1 hq0 hq1 hd
  · have hdle : houseD p q ≤ 0 := le_of_not_gt hd
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    have hp : p = 0 := by dsimp [houseD] at hdle; linarith
    have hq : q = 0 := by dsimp [houseD] at hdle; linarith
    subst p
    subst q
    simpa [houseSide, houseD, houseB] using houseV_gt_three.le

theorem house_witness_center : 1 - (1 + houseT) * houseY = 2 * houseT := by
  unfold houseT houseY
  nlinarith [houseH_sq]

theorem house_witness_stationary :
    (2 + houseY) * houseT = 1 - houseY := by
  unfold houseT houseY
  nlinarith [houseH_sq]

/-- The signed objective of the displayed coordinate witness. -/
theorem house_witness_objective :
    2 * houseY * (1 - houseT ^ 2) -
      (1 - (1 + houseT) * houseY) ^ 2 + 4 * (1 - houseY) = houseV := by
  rw [house_witness_center]
  unfold houseY houseT houseV
  have hc := congrArg (fun r : ℝ => r * houseH) houseH_sq
  nlinarith only [houseH_sq, hc]

theorem houseB_witness : houseB houseY houseY = houseY * (1 - houseY) := by
  have hy0 := houseY_bounds.1.le
  have hy1 := houseY_bounds.2.le
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ houseY * (1 - houseY))).mp
  change houseB houseY houseY ^ 2 = (houseY * (1 - houseY)) ^ 2
  rw [houseB_sq houseY houseY hy0 hy1 hy0 hy1]
  ring

theorem houseSide_witness : houseSide houseT houseY houseY = houseV := by
  calc
    houseSide houseT houseY houseY =
        2 * houseY * (1 - houseT ^ 2) -
          (1 - (1 + houseT) * houseY) ^ 2 + 4 * (1 - houseY) := by
      unfold houseSide
      rw [houseB_witness]
      unfold houseD
      ring
    _ = houseV := house_witness_objective

/-- An attained scalar maximum, with no graph or matrix premise. -/
theorem house_scalar_maximum :
    (∀ t p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      houseSide t p q ≤ houseV) ∧
    (0 < houseT ∧ houseT < 1) ∧ (0 < houseY ∧ houseY < 1) ∧
    houseSide houseT houseY houseY = houseV ∧ Irrational houseV := by
  exact ⟨houseSide_le, houseT_bounds, houseY_bounds, houseSide_witness, houseV_irrational⟩

/-! The following are explicit three-coordinate checks. No assertion about
positive semidefinite matrices, the supported correlation section, or the
reduction of arbitrary feasible graph configurations is added. -/

noncomputable def houseDot (v w : ℝ × ℝ × ℝ) : ℝ :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

noncomputable def houseU1 : ℝ × ℝ × ℝ :=
  (0, Real.sqrt houseY, Real.sqrt (1 - houseY))

noncomputable def houseU2 : ℝ × ℝ × ℝ :=
  (Real.sqrt houseY * Real.sqrt (1 - houseT ^ 2),
    -Real.sqrt houseY * houseT, Real.sqrt (1 - houseY))

noncomputable def houseU3 : ℝ × ℝ × ℝ := (1, 0, 0)
noncomputable def houseU4 : ℝ × ℝ × ℝ :=
  (houseT, Real.sqrt (1 - houseT ^ 2), 0)
noncomputable def houseU5 : ℝ × ℝ × ℝ := (0, 0, 1)

theorem house_witness_square_roots :
    (Real.sqrt houseY) ^ 2 = houseY ∧
    (Real.sqrt (1 - houseY)) ^ 2 = 1 - houseY ∧
    (Real.sqrt (1 - houseT ^ 2)) ^ 2 = 1 - houseT ^ 2 := by
  obtain ⟨ht0, ht1⟩ := houseT_bounds
  refine ⟨Real.sq_sqrt houseY_bounds.1.le, Real.sq_sqrt (by linarith [houseY_bounds.2]),
    Real.sq_sqrt ?_⟩
  nlinarith

theorem house_coordinate_unit_norms :
    houseDot houseU1 houseU1 = 1 ∧ houseDot houseU2 houseU2 = 1 ∧
    houseDot houseU3 houseU3 = 1 ∧ houseDot houseU4 houseU4 = 1 ∧
    houseDot houseU5 houseU5 = 1 := by
  obtain ⟨ha, hb, hc⟩ := house_witness_square_roots
  have hac := congrArg (fun r : ℝ => (Real.sqrt houseY) ^ 2 * r) hc
  dsimp [houseDot, houseU1, houseU2, houseU3, houseU4, houseU5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [ha, hb, hc, hac]

theorem house_coordinate_nonedges :
    houseDot houseU1 houseU3 = 0 ∧ houseDot houseU2 houseU4 = 0 ∧
    houseDot houseU3 houseU5 = 0 ∧ houseDot houseU4 houseU5 = 0 := by
  dsimp [houseDot, houseU1, houseU2, houseU3, houseU4, houseU5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem house_coordinate_edges :
    houseDot houseU1 houseU2 = 2 * houseT ∧
    houseDot houseU1 houseU4 = Real.sqrt houseY * Real.sqrt (1 - houseT ^ 2) ∧
    houseDot houseU2 houseU3 = Real.sqrt houseY * Real.sqrt (1 - houseT ^ 2) ∧
    houseDot houseU3 houseU4 = houseT ∧
    houseDot houseU1 houseU5 = Real.sqrt (1 - houseY) ∧
    houseDot houseU2 houseU5 = Real.sqrt (1 - houseY) := by
  obtain ⟨ha, hb, _⟩ := house_witness_square_roots
  have hat := congrArg (fun r : ℝ => r * houseT) ha
  dsimp [houseDot, houseU1, houseU2, houseU3, houseU4, houseU5]
  constructor
  · nlinarith only [hat, hb, house_witness_center]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Objective of the five explicit unit-coordinate triples. -/
theorem house_coordinate_objective :
    -(houseDot houseU1 houseU2) ^ 2 + (houseDot houseU1 houseU4) ^ 2 +
      (houseDot houseU2 houseU3) ^ 2 + 2 * (houseDot houseU1 houseU5) ^ 2 +
      2 * (houseDot houseU2 houseU5) ^ 2 = houseV := by
  obtain ⟨h12, h14, h23, _, h15, h25⟩ := house_coordinate_edges
  obtain ⟨ha, hb, hc⟩ := house_witness_square_roots
  simp only [h12, h14, h23, h15, h25, mul_pow, ha, hb, hc]
  have ho := house_witness_objective
  rw [house_witness_center] at ho
  linarith

end UnifiedPSD.HouseScalar

#print axioms UnifiedPSD.HouseScalar.houseH
#print axioms UnifiedPSD.HouseScalar.houseY
#print axioms UnifiedPSD.HouseScalar.houseT
#print axioms UnifiedPSD.HouseScalar.houseV
#print axioms UnifiedPSD.HouseScalar.houseDiagonal
#print axioms UnifiedPSD.HouseScalar.houseRational
#print axioms UnifiedPSD.HouseScalar.houseD
#print axioms UnifiedPSD.HouseScalar.houseB
#print axioms UnifiedPSD.HouseScalar.houseSide
#print axioms UnifiedPSD.HouseScalar.houseDot
#print axioms UnifiedPSD.HouseScalar.houseU1
#print axioms UnifiedPSD.HouseScalar.houseU2
#print axioms UnifiedPSD.HouseScalar.houseU3
#print axioms UnifiedPSD.HouseScalar.houseU4
#print axioms UnifiedPSD.HouseScalar.houseU5
#print axioms UnifiedPSD.HouseScalar.houseH_sq
#print axioms UnifiedPSD.HouseScalar.houseH_bounds
#print axioms UnifiedPSD.HouseScalar.houseY_bounds
#print axioms UnifiedPSD.HouseScalar.houseT_bounds
#print axioms UnifiedPSD.HouseScalar.houseV_gt_three
#print axioms UnifiedPSD.HouseScalar.houseV_irrational
#print axioms UnifiedPSD.HouseScalar.house_gap_identity
#print axioms UnifiedPSD.HouseScalar.houseDiagonal_le
#print axioms UnifiedPSD.HouseScalar.houseDiagonal_witness
#print axioms UnifiedPSD.HouseScalar.house_fixed_product_gap_identity
#print axioms UnifiedPSD.HouseScalar.houseRational_le_diagonal
#print axioms UnifiedPSD.HouseScalar.houseRational_le
#print axioms UnifiedPSD.HouseScalar.houseB_sq
#print axioms UnifiedPSD.HouseScalar.house_quadratic_gap_identity
#print axioms UnifiedPSD.HouseScalar.houseSide_le_of_pos
#print axioms UnifiedPSD.HouseScalar.houseSide_le
#print axioms UnifiedPSD.HouseScalar.house_witness_center
#print axioms UnifiedPSD.HouseScalar.house_witness_stationary
#print axioms UnifiedPSD.HouseScalar.house_witness_objective
#print axioms UnifiedPSD.HouseScalar.houseB_witness
#print axioms UnifiedPSD.HouseScalar.houseSide_witness
#print axioms UnifiedPSD.HouseScalar.house_scalar_maximum
#print axioms UnifiedPSD.HouseScalar.house_witness_square_roots
#print axioms UnifiedPSD.HouseScalar.house_coordinate_unit_norms
#print axioms UnifiedPSD.HouseScalar.house_coordinate_nonedges
#print axioms UnifiedPSD.HouseScalar.house_coordinate_edges
#print axioms UnifiedPSD.HouseScalar.house_coordinate_objective
