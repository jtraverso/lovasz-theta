import HouseWeightedCoordinates

/-! # The six-weight house objective and its side-roof branch -/

open scoped BigOperators

namespace UnifiedPSD.HouseWeightedObjectives

open GraphHouse HouseWeightedCoordinates HouseCoordinateMaximum HouseGramCoordinates
open DiagonalCouplingSupport DiagonalCouplingMaximum HouseScalar
open GraphAllocation GraphRationality

noncomputable section

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  alpha : ℝ
  beta : ℝ

def weightVector (w : Weights) : Fin 6 → ℝ := ![w.a, w.b, w.c, w.d, w.alpha, w.beta]
def edgeWeight (w : Weights) (e : house.edgeSet) : ℝ := weightVector w (GraphHouse.edgeEquiv.symm e)

def score (w : Weights) (R : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  w.a * (R 0 3) ^ 2 + w.b * (R 1 2) ^ 2 + w.c * (R 0 1) ^ 2 +
    w.d * (R 2 3) ^ 2 + w.alpha * (R 0 4) ^ 2 + w.beta * (R 1 4) ^ 2

def value (w : Weights) : ℝ := phi house (edgeWeight w)

theorem objective_eq_score (w : Weights) (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation house R) : objective house (edgeWeight w) R = score w R := by
  unfold GraphRationality.objective
  change (∑ e, edgeWeight w e * (R (GraphReciprocal.edgeLeft house e) (GraphReciprocal.edgeRight house e)) ^ 2) = _
  rw [← GraphHouse.edgeEquiv.sum_comp]
  have hw (i : Fin 6) : edgeWeight w (GraphHouse.edgeEquiv i) = weightVector w i := by
    simp only [edgeWeight, Equiv.symm_apply_apply]
  simp_rw [hw]
  change (∑ i : Fin 6, weightVector w i * (R (GraphReciprocal.edgeLeft house (GraphHouse.edgeLabel i))
    (GraphReciprocal.edgeRight house (GraphHouse.edgeLabel i))) ^ 2) = _
  simp_rw [GraphHouse.edgeLabel_value R hR]
  simp [Fin.sum_univ_succ, weightVector, GraphHouse.ends, score, add_assoc]

theorem score_le_value (w : Weights) (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation house R) : score w R ≤ value w := by
  rw [← objective_eq_score w R hR]
  exact objective_le_phi house (edgeWeight w) R hR

theorem value_attained (w : Weights) : ∃ R : Matrix (Fin 5) (Fin 5) ℝ,
    SupportedCorrelation house R ∧ score w R = value w := by
  obtain ⟨R, hR, he⟩ := phi_attained house (edgeWeight w)
  exact ⟨R, hR, by simpa only [value, objective_eq_score w R hR] using he⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

def weightedDiagonal (a alpha t : ℝ) : Coord I → ℝ
  | none => a * (1 - t ^ 2)
  | some none => alpha
  | some (some _) => 0

def coordinateValue (w : Weights) (t : ℝ) (u v : Coord I → ℝ) : ℝ :=
  w.d * t ^ 2 + DiagonalCouplingSupport.objective
    (weightedDiagonal w.a w.alpha t) (weightedDiagonal w.b w.beta t) (couplingDiagonal t) w.c u v

omit [DecidableEq I] in
theorem weightedDiagonal_formula (a alpha t : ℝ) (u : Coord I → ℝ) :
    diagonalValue (weightedDiagonal a alpha t) u = a * (1 - t ^ 2) * u side ^ 2 + alpha * u roof ^ 2 := by
  simp [diagonalValue, weightedDiagonal, Fintype.sum_option, side, roof]

omit [DecidableEq I] in
theorem coordinateValue_formula (w : Weights) (t : ℝ) (u v : Coord I → ℝ) :
    coordinateValue w t u v = w.d * t ^ 2 +
      (1 - t ^ 2) * (w.a * u side ^ 2 + w.b * v side ^ 2) +
      w.alpha * u roof ^ 2 + w.beta * v roof ^ 2 +
      w.c * (coupling (couplingDiagonal t) u v) ^ 2 := by
  unfold coordinateValue DiagonalCouplingSupport.objective
  rw [weightedDiagonal_formula, weightedDiagonal_formula]
  ring

theorem score_coordinateMatrix (w : Weights) (t s : ℝ) (hts : t ^ 2 + s ^ 2 = 1)
    (u v : Coord I → ℝ) : score w (coordinateMatrix t s u v) = coordinateValue w t u v := by
  obtain ⟨h01, h03, h12, h23, h04, h14⟩ := vector_entries t s u v
  simp only [score, coordinateMatrix, Matrix.gram_apply, coordinateFamily]
  change w.a * (inner ℝ (vectorP u) (vectorY t s)) ^ 2 +
    w.b * (inner ℝ (vectorQ t s v) vectorX) ^ 2 +
    w.c * (inner ℝ (vectorP u) (vectorQ t s v)) ^ 2 +
    w.d * (inner ℝ (vectorX : Ambient I) (vectorY t s)) ^ 2 +
    w.alpha * (inner ℝ (vectorP u) vectorZ) ^ 2 +
    w.beta * (inner ℝ (vectorQ t s v) vectorZ) ^ 2 = _
  rw [h01, h03, h12, h23, h04, h14, coordinateValue_formula]
  have hs : s ^ 2 = 1 - t ^ 2 := by linarith
  simp only [mul_pow, hs]
  ring

def sideValue (w : Weights) (t p q : ℝ) : ℝ :=
  w.d * t ^ 2 + (1 - t ^ 2) * (w.a * p + w.b * q) +
    w.alpha * (1 - p) + w.beta * (1 - q) +
    w.c * ((1 - p) * (1 - q) + t ^ 2 * p * q) +
    2 * |w.c| * t * houseB p q

omit [DecidableEq I] in
/-- All signs of the two coordinate vectors are bounded by the printed branch. -/
theorem side_roof_upper (w : Weights) (t : ℝ) (u v : Coord I → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1)
    (huz : ∀ i, u (some (some i)) = 0) (hvz : ∀ i, v (some (some i)) = 0) :
    coordinateValue w t u v ≤ sideValue w |t| (u side ^ 2) (v side ^ 2) := by
  let p := u side ^ 2
  let q := v side ^ 2
  have hur : u roof ^ 2 = 1 - p := by
    have h := hu
    simp only [normSq, Fintype.sum_option, huz, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] at h
    change u side ^ 2 + u roof ^ 2 = 1 at h
    dsimp [p]
    linarith
  have hvr : v roof ^ 2 = 1 - q := by
    have h := hv
    simp only [normSq, Fintype.sum_option, hvz, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] at h
    change v side ^ 2 + v roof ^ 2 = 1 at h
    dsimp [q]
    linarith
  let a := u side * v side * u roof * v roof
  have ha : a ^ 2 = p * q * (1 - p) * (1 - q) := by
    dsimp [a, p, q]
    rw [show 1 - u side ^ 2 = u roof ^ 2 from hur.symm,
      show 1 - v side ^ 2 = v roof ^ 2 from hvr.symm]
    ring
  have hB : houseB p q = |a| := by unfold houseB; rw [← ha, Real.sqrt_sq_eq_abs]
  have hcross : -(w.c * t * a) ≤ |w.c| * |t| * houseB p q := by
    simpa only [abs_neg, abs_mul, hB] using le_abs_self (-(w.c * t * a))
  have hcoup : coupling (couplingDiagonal t) u v = -t * u side * v side + u roof * v roof := by
    simp [coupling, couplingDiagonal, Fintype.sum_option, huz, hvz, side, roof]
  have hcoup2 : (coupling (couplingDiagonal t) u v) ^ 2 =
      t ^ 2 * p * q + (1 - p) * (1 - q) - 2 * t * a := by
    rw [hcoup, ← hur, ← hvr]
    dsimp [p, q, a]
    ring
  rw [coordinateValue_formula, hur, hvr, hcoup2]
  change w.d * t ^ 2 + (1 - t ^ 2) * (w.a * p + w.b * q) +
    w.alpha * (1 - p) + w.beta * (1 - q) +
    w.c * (t ^ 2 * p * q + (1 - p) * (1 - q) - 2 * t * a) ≤ sideValue w |t| p q
  unfold sideValue
  rw [sq_abs]
  nlinarith

end

end UnifiedPSD.HouseWeightedObjectives
