import HouseWeightedObjectives

/-! # The cycle branch of the six-weight house identity

The four adjacent budgets yield an explicit convex combination of the seven
cycle matchings. Each extreme value is realized by an actual house matrix
with zero roof correlations.
-/

open scoped BigOperators

namespace UnifiedPSD.HouseCycleBranch

open HouseWeightedObjectives HouseWeightedCoordinates HouseCoordinateMaximum
open DiagonalCouplingSupport DiagonalCouplingMaximum HouseGramCoordinates
open GraphAllocation GraphHouse C4Gram

noncomputable section

def cycleValues (w : Weights) : Fin 7 → ℝ := ![0, w.a, w.b, w.c, w.d, w.a + w.b, w.c + w.d]
def cycleMaximum (w : Weights) : ℝ := Finset.univ.sup' Finset.univ_nonempty (cycleValues w)

theorem cycleValues_le (w : Weights) (i : Fin 7) : cycleValues w i ≤ cycleMaximum w :=
  Finset.le_sup' (cycleValues w) (Finset.mem_univ i)

theorem cycle_budget_bound (w : Weights) (z : Fin 4 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1) :
    w.a * z 0 + w.b * z 2 + w.c * z 1 + w.d * z 3 ≤ cycleMaximum w := by
  let p := min (z 0) (z 2)
  let q := min (z 1) (z 3)
  have hp : 0 ≤ p := le_min (hz 0) (hz 2)
  have hq : 0 ≤ q := le_min (hz 1) (hz 3)
  have hp0 : p ≤ z 0 := min_le_left _ _
  have hp2 : p ≤ z 2 := min_le_right _ _
  have hq1 : q ≤ z 1 := min_le_left _ _
  have hq3 : q ≤ z 3 := min_le_right _ _
  have hmax := opposite_maxima_sum_le_one z h01 h12 h23 h30
  have hid0 := min_add_max (z 0) (z 2)
  have hid1 := min_add_max (z 1) (z 3)
  have hempty : 0 ≤ 1 - (z 0 + z 1 + z 2 + z 3) + p + q := by dsimp [p, q]; linarith
  let mass : Fin 7 → ℝ := ![1 - (z 0 + z 1 + z 2 + z 3) + p + q,
    z 0 - p, z 2 - p, z 1 - q, z 3 - q, p, q]
  have hm : ∀ i, 0 ≤ mass i := by
    intro i
    fin_cases i
    · exact hempty
    · exact sub_nonneg.mpr hp0
    · exact sub_nonneg.mpr hp2
    · exact sub_nonneg.mpr hq1
    · exact sub_nonneg.mpr hq3
    · exact hp
    · exact hq
  have hs : (∑ i, mass i) = 1 := by simp [mass, Fin.sum_univ_succ]; ring
  have hvalue : (∑ i, mass i * cycleValues w i) =
      w.a * z 0 + w.b * z 2 + w.c * z 1 + w.d * z 3 := by
    simp [mass, cycleValues, Fin.sum_univ_succ]
    ring
  rw [← hvalue]
  calc
    _ ≤ ∑ i, mass i * cycleMaximum w := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (cycleValues_le w i) (hm i))
    _ = cycleMaximum w := by rw [← Finset.sum_mul, hs, one_mul]

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cycle_gram_bound (w : Weights) (P Q X Y : H)
    (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1)
    (hPX : inner ℝ P X = 0) (hQY : inner ℝ Q Y = 0) :
    w.a * (inner ℝ P Y) ^ 2 + w.b * (inner ℝ Q X) ^ 2 +
      w.c * (inner ℝ P Q) ^ 2 + w.d * (inner ℝ X Y) ^ 2 ≤ cycleMaximum w := by
  let U : Fin 4 → H := ![Y, P, Q, X]
  have hU : ∀ i, ‖U i‖ = 1 := by intro i; fin_cases i <;> assumption
  have h02 : inner ℝ (U 0) (U 2) = 0 := by
    change inner ℝ Y Q = 0
    rw [real_inner_comm, hQY]
  have h13 : inner ℝ (U 1) (U 3) = 0 := hPX
  obtain ⟨h01, h12, h23, h30⟩ := c4GramSquares_budgets U hU h02 h13
  have h := cycle_budget_bound w (c4GramSquares U) (c4GramSquares_nonneg U) h01 h12 h23 h30
  simpa [c4GramSquares, U, real_inner_comm] using h

end Inner

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem coordinate_without_roof (w : Weights) (t : ℝ) (ht : |t| ≤ 1)
    (u v : Coord I → ℝ) (hu : normSq u = 1) (hv : normSq v = 1)
    (hur : u roof = 0) (hvr : v roof = 0) : coordinateValue w t u v ≤ cycleMaximum w := by
  let s := Real.sqrt (1 - t ^ 2)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  have hs : t ^ 2 + s ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - t ^ 2)]; ring
  have h := cycle_gram_bound w (vectorP u) (vectorQ t s v) vectorX (vectorY t s)
    (vectorP_unit u hu) (vectorQ_unit t s hs v hv) vectorX_unit (vectorY_unit t s hs)
    (vector_nonedges t s u v).1 (vector_nonedges t s u v).2.1
  obtain ⟨h01, h03, h12, h23, _, _⟩ := vector_entries t s u v
  rw [h01, h03, h12, h23] at h
  rw [coordinateValue_formula, hur, hvr]
  have hs2 : s ^ 2 = 1 - t ^ 2 := by linarith
  simp only [mul_pow, hs2] at h
  nlinarith

def cycleT (i : Fin 7) : ℝ := if i = 4 ∨ i = 6 then 1 else 0

def cycleUIndex (i : Fin 7) : Coord (Fin 2) :=
  if i = 1 ∨ i = 5 then side else some (some 0)

def cycleVIndex (i : Fin 7) : Coord (Fin 2) :=
  if i = 2 ∨ i = 5 then side else if i = 0 ∨ i = 4 then some (some 1) else some (some 0)

theorem cycle_coordinate_value (w : Weights) (i : Fin 7) :
    coordinateValue w (cycleT i) (coordinate (cycleUIndex i)) (coordinate (cycleVIndex i)) = cycleValues w i := by
  simp only [coordinateValue, DiagonalCouplingSupport.objective,
    diagonalValue_coordinate, coupling_coordinate]
  fin_cases i <;> norm_num [cycleT, cycleUIndex, cycleVIndex, cycleValues,
    weightedDiagonal, couplingDiagonal, side, add_comm]

/-- Every one of the seven signed matching values is attained with zero roof entries. -/
theorem cycle_value_realized (w : Weights) (i : Fin 7) :
    ∃ R : Matrix (Fin 5) (Fin 5) ℝ, SupportedCorrelation house R ∧ score w R = cycleValues w i := by
  let t := cycleT i
  have hs : t ^ 2 + (1 - t) ^ 2 = 1 := by fin_cases i <;> norm_num [t, cycleT]
  let u := coordinate (cycleUIndex i)
  let v := coordinate (cycleVIndex i)
  refine ⟨coordinateMatrix t (1 - t) u v,
    coordinateMatrix_supported t (1 - t) hs u v (normSq_coordinate _) (normSq_coordinate _), ?_⟩
  rw [score_coordinateMatrix w t (1 - t) hs]
  exact cycle_coordinate_value w i

theorem cycleMaximum_le_value (w : Weights) : cycleMaximum w ≤ value w := by
  apply Finset.sup'_le
  intro i _
  obtain ⟨R, hR, he⟩ := cycle_value_realized w i
  rw [← he]
  exact score_le_value w R hR

end

end UnifiedPSD.HouseCycleBranch
