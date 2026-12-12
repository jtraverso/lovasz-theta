import HouseWeightedObjectives
import BookEdges

/-! # The triangle branch for arbitrary real house weights

The triangle value is its actual compact sparse-PSD optimum. Gram matrices
bound the roof branch in every dimension, and a maximizing triangle is
embedded into the house independently of the bottom edge.
-/

open scoped BigOperators

namespace UnifiedPSD.HouseTriangleBranch

open HouseWeightedObjectives HouseWeightedCoordinates HouseCoordinateMaximum HouseGramCoordinates
open GraphAllocation GraphRationality GraphHouse DiagonalCouplingSupport DiagonalCouplingMaximum
open BookGraphCoordinates BookPoisson

noncomputable section

abbrev TriangleVertex := BookVertex Unit
abbrev triangle := @bookGraph Unit

def triangleLabelWeight (w : Weights) : BookEdge Unit → ℝ
  | none => w.c
  | some (.inl _) => w.alpha
  | some (.inr _) => w.beta

def triangleWeight (w : Weights) (e : triangle.edgeSet) : ℝ :=
  triangleLabelWeight w (BookEdges.edgeEquiv.symm e)

def triangleValue (w : Weights) : ℝ := phi triangle (triangleWeight w)

theorem triangle_objective_eq (w : Weights) (R : Matrix TriangleVertex TriangleVertex ℝ)
    (hR : SupportedCorrelation triangle R) :
    GraphRationality.objective triangle (triangleWeight w) R =
      w.alpha * (R firstHub (Sum.inr ())) ^ 2 + w.beta * (R secondHub (Sum.inr ())) ^ 2 +
        w.c * (R firstHub secondHub) ^ 2 := by
  unfold GraphRationality.objective
  change (∑ e, triangleWeight w e *
    (R (GraphReciprocal.edgeLeft triangle e) (GraphReciprocal.edgeRight triangle e)) ^ 2) = _
  rw [BookEdges.sum_edges]
  have hw (e : BookEdge Unit) : triangleWeight w (BookEdges.edgeLabel e) = triangleLabelWeight w e := by
    change triangleLabelWeight w (BookEdges.edgeEquiv.symm (BookEdges.edgeEquiv e)) = _
    rw [Equiv.symm_apply_apply]
  simp only [hw, BookEdges.edge_value R hR]
  simp [triangleLabelWeight]
  ring

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def triangleFamily (P Q Z : H) : TriangleVertex → H
  | .inl false => P
  | .inl true => Q
  | .inr _ => Z

theorem triangleGram_supported (P Q Z : H) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hz : ‖Z‖ = 1) :
    SupportedCorrelation triangle (Matrix.gram ℝ (triangleFamily P Q Z)) := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [triangleFamily, Matrix.gram_apply, hp, hq, hz]
  · intro i j hij hn
    fin_cases i <;> fin_cases j <;> simp_all [triangle, bookGraph]

/-- Arbitrary-dimensional roof triples are bounded by the true triangle optimum. -/
theorem triangle_gram_bound (w : Weights) (P Q Z : H) (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hz : ‖Z‖ = 1) :
    w.alpha * (inner ℝ P Z) ^ 2 + w.beta * (inner ℝ Q Z) ^ 2 +
      w.c * (inner ℝ P Q) ^ 2 ≤ triangleValue w := by
  have hR := triangleGram_supported P Q Z hp hq hz
  have h := objective_le_phi triangle (triangleWeight w) (Matrix.gram ℝ (triangleFamily P Q Z)) hR
  rw [triangle_objective_eq w _ hR] at h
  simpa only [triangleValue, Matrix.gram_apply, triangleFamily, firstHub, secondHub] using h

end Inner

theorem bottom_bound (d t : ℝ) (ht : |t| ≤ 1) : d * t ^ 2 ≤ max 0 d := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  by_cases hd : 0 ≤ d
  · rw [max_eq_right hd]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr ht2)]
  · rw [max_eq_left (le_of_not_ge hd)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (sq_nonneg t)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem coordinate_without_side (w : Weights) (t : ℝ) (ht : |t| ≤ 1)
    (u v : Coord I → ℝ) (hu : normSq u = 1) (hv : normSq v = 1)
    (hus : u side = 0) (hvs : v side = 0) :
    coordinateValue w t u v ≤ triangleValue w + max 0 w.d := by
  let U : EuclideanSpace ℝ (Coord I) := WithLp.toLp 2 u
  let V : EuclideanSpace ℝ (Coord I) := WithLp.toLp 2 v
  let Z : EuclideanSpace ℝ (Coord I) := EuclideanSpace.single roof 1
  have h := triangle_gram_bound w U V Z ((normSq_one_iff_euclidean_unit u).mp hu)
    ((normSq_one_iff_euclidean_unit v).mp hv) (by simp [Z])
  change u none = 0 at hus
  change v none = 0 at hvs
  have hc : coupling (couplingDiagonal t) u v = inner ℝ U V := by
    simp [coupling, couplingDiagonal, EuclideanSpace.inner_toLp_toLp, U, V,
      dotProduct, Fintype.sum_option, hus, hvs, mul_comm]
  rw [coordinateValue_formula, hc]
  have hroof : w.alpha * u roof ^ 2 + w.beta * v roof ^ 2 + w.c * (inner ℝ U V) ^ 2 ≤ triangleValue w := by
    simpa [U, V, Z, EuclideanSpace.inner_single_right] using h
  simp only [side, hus, hvs, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  linarith [hroof, bottom_bound w.d t ht]

def roofPack (u : TriangleVertex → ℝ) : Coord Bool → ℝ
  | none => 0
  | some none => u (.inr ())
  | some (some b) => u (.inl b)

theorem normSq_roofPack (u : TriangleVertex → ℝ) : normSq (roofPack u) = normSq u := by
  simp [normSq, roofPack, Fintype.sum_option, Fintype.sum_sum_type, add_comm]

theorem coupling_roofPack (t : ℝ) (u v : TriangleVertex → ℝ) :
    coupling (couplingDiagonal t) (roofPack u) (roofPack v) = ∑ i, u i * v i := by
  simp [coupling, couplingDiagonal, roofPack, Fintype.sum_option, Fintype.sum_sum_type, add_comm]

def bottomChoice (d : ℝ) : ℝ := if 0 ≤ d then 1 else 0

theorem bottomChoice_norm (d : ℝ) : bottomChoice d ^ 2 + (1 - bottomChoice d) ^ 2 = 1 := by
  unfold bottomChoice
  split_ifs <;> norm_num

theorem bottomChoice_value (d : ℝ) : d * bottomChoice d ^ 2 = max 0 d := by
  unfold bottomChoice
  split_ifs with h
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]

/-- A maximizing triangle and the best bottom edge coexist in a supported house matrix. -/
theorem triangle_branch_realized (w : Weights) :
    ∃ R : Matrix (Fin 5) (Fin 5) ℝ, SupportedCorrelation house R ∧
      score w R = triangleValue w + max 0 w.d := by
  obtain ⟨T, hT, hvalue⟩ := phi_attained triangle (triangleWeight w)
  obtain ⟨u, v, hu, hv, h01, h04, h14⟩ := BookGraphCoordinates.coordinates_of_supported T hT
  let t := bottomChoice w.d
  let R := coordinateMatrix t (1 - t) (roofPack u) (roofPack v)
  have hnorm : t ^ 2 + (1 - t) ^ 2 = 1 := bottomChoice_norm w.d
  refine ⟨R, coordinateMatrix_supported t (1 - t) hnorm _ _
    (by rw [normSq_roofPack]; exact hu) (by rw [normSq_roofPack]; exact hv), ?_⟩
  change score w (coordinateMatrix t (1 - t) (roofPack u) (roofPack v)) = _
  rw [score_coordinateMatrix w t (1 - t) hnorm, coordinateValue_formula, coupling_roofPack]
  simp only [roofPack, side, roof, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  rw [← h01, ← h04 (), ← h14 ()]
  rw [triangle_objective_eq w T hT] at hvalue
  have hbottom : w.d * t ^ 2 = max 0 w.d := bottomChoice_value w.d
  rw [hbottom]
  unfold triangleValue
  linarith

theorem triangleBranch_le_value (w : Weights) : triangleValue w + max 0 w.d ≤ value w := by
  obtain ⟨R, hR, he⟩ := triangle_branch_realized w
  rw [← he]
  exact score_le_value w R hR

end

end UnifiedPSD.HouseTriangleBranch
