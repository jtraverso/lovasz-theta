import HouseCoordinateMaximum
import UnifiedPSD.C4Gram

/-! # Coordinates extracted from arbitrary feasible house Gram vectors

The two side directions and the roof are constructed from the supplied
unit vectors. Their common residual components are kept in the original
ambient Euclidean space; no unproved dimension reduction is required.
-/

open scoped BigOperators

namespace UnifiedPSD.HouseGramCoordinates

open HouseCoordinateMaximum HouseScalar DiagonalCouplingSupport DiagonalCouplingMaximum

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Space (I : Type*) := EuclideanSpace ℝ I

def pack (a b : ℝ) (w : Space I) : Coord I → ℝ
  | none => a
  | some none => b
  | some (some i) => w i

omit [DecidableEq I] in
theorem normSq_pack (a b : ℝ) (w : Space I) :
    normSq (pack a b w) = a ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
  have hn := normSq_eq_euclidean_norm_sq (fun i => w i)
  change normSq (fun i => w i) = ‖w‖ ^ 2 at hn
  simp only [normSq, Fintype.sum_option, pack]
  change a ^ 2 + (b ^ 2 + normSq (fun i => w i)) = _
  rw [hn]
  ring

omit [DecidableEq I] in
theorem coupling_pack (t a b c d : ℝ) (w z : Space I) :
    coupling (couplingDiagonal t) (pack a b w) (pack c d z) =
      -t * a * c + b * d + inner ℝ w z := by
  simp only [coupling, couplingDiagonal, pack, Fintype.sum_option, one_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  have he : (∑ i, z i * w i) = ∑ i, w i * z i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he]
  ring

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def planeDirection (X Y : H) (t s : ℝ) : H := s⁻¹ • (Y - t • X)

theorem planeDirection_inner (X Y : H) (t s : ℝ)
    (hX : inner ℝ X X = 1) (hY : inner ℝ Y Y = 1)
    (ht : inner ℝ X Y = t) (hs : s ^ 2 = 1 - t ^ 2) (hs0 : s ≠ 0) :
    inner ℝ (planeDirection X Y t s) (planeDirection X Y t s) = 1 ∧
      inner ℝ (planeDirection X Y t s) (planeDirection Y X t s) = -t := by
  have ht' : inner ℝ Y X = t := by rw [real_inner_comm, ht]
  constructor
  · simp only [planeDirection, inner_smul_left, inner_smul_right, conj_trivial,
      inner_sub_left, inner_sub_right, hX, hY, ht, ht']
    field_simp
    nlinarith
  · simp only [planeDirection, inner_smul_left, inner_smul_right, conj_trivial,
      inner_sub_left, inner_sub_right, hX, hY, ht, ht']
    field_simp
    have h := congrArg (t * ·) hs
    nlinarith

theorem planeDirection_roof (X Y Z : H) (t s : ℝ)
    (hxz : inner ℝ X Z = 0) (hyz : inner ℝ Y Z = 0) :
    inner ℝ (planeDirection X Y t s) Z = 0 := by
  simp [planeDirection, inner_smul_left, inner_sub_left, hxz, hyz]

theorem side_projection (P X Y : H) (t s : ℝ) (hPX : inner ℝ P X = 0) (hs0 : s ≠ 0) :
    inner ℝ P Y = s * inner ℝ P (planeDirection X Y t s) ∧
      inner ℝ P (planeDirection Y X t s) = -t * inner ℝ P (planeDirection X Y t s) := by
  simp only [planeDirection, inner_smul_right, inner_sub_right, hPX, mul_zero, sub_zero]
  field_simp
  simp

def residual (P A Z : H) : H := P - (inner ℝ P A) • A - (inner ℝ P Z) • Z

theorem residual_norm (P A Z : H)
    (hP : inner ℝ P P = 1) (hA : inner ℝ A A = 1) (hZ : inner ℝ Z Z = 1)
    (hAZ : inner ℝ A Z = 0) :
    ‖residual P A Z‖ ^ 2 = 1 - (inner ℝ P A) ^ 2 - (inner ℝ P Z) ^ 2 := by
  have hZA : inner ℝ Z A = 0 := by rw [real_inner_comm, hAZ]
  have hAP := real_inner_comm A P
  have hZP := real_inner_comm Z P
  rw [← real_inner_self_eq_norm_sq]
  simp only [residual, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hP, hA, hZ, hAZ, hZA, hAP, hZP]
  ring

theorem residual_inner (P Q A B Z : H) (t : ℝ)
    (hAB : inner ℝ A B = -t) (hAZ : inner ℝ A Z = 0) (hBZ : inner ℝ B Z = 0)
    (hZ : inner ℝ Z Z = 1)
    (hPB : inner ℝ P B = -t * inner ℝ P A)
    (hQA : inner ℝ Q A = -t * inner ℝ Q B) :
    inner ℝ (residual P A Z) (residual Q B Z) =
      inner ℝ P Q + t * (inner ℝ P A) * (inner ℝ Q B) - (inner ℝ P Z) * (inner ℝ Q Z) := by
  have hZA : inner ℝ Z A = 0 := by rw [real_inner_comm, hAZ]
  have hZB : inner ℝ Z B = 0 := by rw [real_inner_comm, hBZ]
  have hAQ : inner ℝ A Q = -t * inner ℝ Q B := by rw [real_inner_comm, hQA]
  have hZQ := real_inner_comm Z Q
  simp only [residual, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hAB, hAZ, hZB, hZ, hPB, hAQ, hZQ]
  ring

end Inner


def gramObjective (P Q X Y Z : Space I) : ℝ :=
  -(inner ℝ P Q) ^ 2 + (inner ℝ P Y) ^ 2 + (inner ℝ Q X) ^ 2 +
    2 * (inner ℝ P Z) ^ 2 + 2 * (inner ℝ Q Z) ^ 2

omit [DecidableEq I] in
/-- Every nondegenerate feasible house Gram representation supplies the
unit coordinate pair to which the proven diagonal support theorem applies. -/
theorem coordinates_of_nondegenerate (P Q X Y Z : Space I)
    (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hPX : inner ℝ P X = 0) (hQY : inner ℝ Q Y = 0)
    (hXZ : inner ℝ X Z = 0) (hYZ : inner ℝ Y Z = 0)
    (hnd : (inner ℝ X Y) ^ 2 < 1) :
    ∃ u v : Coord I → ℝ, normSq u = 1 ∧ normSq v = 1 ∧
      coordinateObjective (inner ℝ X Y) u v = gramObjective P Q X Y Z := by
  let t := inner ℝ X Y
  let s := Real.sqrt (1 - t ^ 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by dsimp [t]; linarith)
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hss : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by dsimp [t]; linarith)
  have hXX : inner ℝ X X = 1 := by simp [hx]
  have hYY : inner ℝ Y Y = 1 := by simp [hy]
  have hZZ : inner ℝ Z Z = 1 := by simp [hz]
  have hPP : inner ℝ P P = 1 := by simp [hp]
  have hQQ : inner ℝ Q Q = 1 := by simp [hq]
  have hYX : inner ℝ Y X = t := by rw [real_inner_comm]
  let A := planeDirection X Y t s
  let B := planeDirection Y X t s
  have hA := planeDirection_inner X Y t s hXX hYY rfl hss hs0
  have hB := planeDirection_inner Y X t s hYY hXX hYX hss hs0
  have hAZ : inner ℝ A Z = 0 := planeDirection_roof X Y Z t s hXZ hYZ
  have hBZ : inner ℝ B Z = 0 := planeDirection_roof Y X Z t s hYZ hXZ
  let a := inner ℝ P A
  let b := inner ℝ P Z
  let c := inner ℝ Q B
  let d := inner ℝ Q Z
  let w := residual P A Z
  let z := residual Q B Z
  have hsideP := side_projection P X Y t s hPX hs0
  have hsideQ := side_projection Q Y X t s hQY hs0
  have hw : ‖w‖ ^ 2 = 1 - a ^ 2 - b ^ 2 := residual_norm P A Z hPP hA.1 hZZ hAZ
  have hzz : ‖z‖ ^ 2 = 1 - c ^ 2 - d ^ 2 := residual_norm Q B Z hQQ hB.1 hZZ hBZ
  have hwz : inner ℝ w z = inner ℝ P Q + t * a * c - b * d :=
    residual_inner P Q A B Z t hA.2 hAZ hBZ hZZ hsideP.2 hsideQ.2
  refine ⟨pack a b w, pack c d z, ?_, ?_, ?_⟩
  · rw [normSq_pack, hw]
    ring
  · rw [normSq_pack, hzz]
    ring
  · have hcoup : coupling (couplingDiagonal t) (pack a b w) (pack c d z) = inner ℝ P Q := by
      rw [coupling_pack, hwz]
      ring
    rw [coordinateObjective_formula, hcoup]
    change (1 - t ^ 2) * (a ^ 2 + c ^ 2) + 2 * b ^ 2 + 2 * d ^ 2 - (inner ℝ P Q) ^ 2 = _
    have hPY : inner ℝ P Y = s * a := hsideP.1
    have hQX : inner ℝ Q X = s * c := hsideQ.1
    unfold gramObjective
    rw [hPY, hQX, ← hss]
    dsimp [b, d]
    ring

/-- Global house upper bound from the original five unit vectors, including
the degenerate endpoint where the two bottom vectors are parallel. -/
theorem gram_upper (P Q X Y Z : Space I)
    (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hPX : inner ℝ P X = 0) (hQY : inner ℝ Q Y = 0)
    (hXZ : inner ℝ X Z = 0) (hYZ : inner ℝ Y Z = 0) :
    gramObjective P Q X Y Z ≤ houseV := by
  by_cases hnd : (inner ℝ X Y) ^ 2 < 1
  · obtain ⟨u, v, hu, hv, heq⟩ := coordinates_of_nondegenerate P Q X Y Z hp hq hx hy hz hPX hQY hXZ hYZ hnd
    rw [← heq]
    exact coordinate_upper (inner ℝ X Y) u v hu hv
  · have hle : (inner ℝ X Y) ^ 2 ≤ 1 := by
      have h : |inner ℝ X Y| ≤ 1 := by simpa [hx, hy] using abs_real_inner_le_norm X Y
      nlinarith [abs_nonneg (inner ℝ X Y), sq_abs (inner ℝ X Y)]
    have he : (inner ℝ X Y) ^ 2 = 1 := le_antisymm hle (le_of_not_gt hnd)
    have hPY := C4Gram.two_orthogonal_square_sum_le_one Y P X hy hp hx hPX
    have hQX := C4Gram.two_orthogonal_square_sum_le_one X Q Y hx hq hy hQY
    have he' : (inner ℝ Y X) ^ 2 = 1 := by
      calc
        (inner ℝ Y X) ^ 2 = (inner ℝ X Y) ^ 2 := by rw [real_inner_comm]
        _ = 1 := he
    rw [he'] at hQX
    rw [he] at hPY
    have hz1 : (inner ℝ P Y) ^ 2 = 0 := by nlinarith [sq_nonneg (inner ℝ P Y)]
    have hz2 : (inner ℝ Q X) ^ 2 = 0 := by nlinarith [sq_nonneg (inner ℝ Q X)]
    have htri := triangle_roof_upper P Q Z hp hq hz
    unfold gramObjective
    rw [hz1, hz2]
    linarith [houseV_gt_three]

end

end UnifiedPSD.HouseGramCoordinates
