import GraphHouse

/-! # The general house coordinate model

All six weighted entries are preserved by the extracted coordinates.
Conversely every unit coordinate pair and every bottom parameter in [-1,1]
is realized by an actual supported house Gram matrix.
-/

open scoped BigOperators

namespace UnifiedPSD.HouseWeightedCoordinates

open HouseGramCoordinates HouseCoordinateMaximum DiagonalCouplingSupport DiagonalCouplingMaximum
open GraphAllocation GraphHouse

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem coordinates_data (P Q X Y Z : Space I)
    (hp : ‖P‖ = 1) (hq : ‖Q‖ = 1) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    (hPX : inner ℝ P X = 0) (hQY : inner ℝ Q Y = 0)
    (hXZ : inner ℝ X Z = 0) (hYZ : inner ℝ Y Z = 0)
    (hnd : (inner ℝ X Y) ^ 2 < 1) :
    ∃ u v : Coord I → ℝ, normSq u = 1 ∧ normSq v = 1 ∧
      inner ℝ P Q = coupling (couplingDiagonal (inner ℝ X Y)) u v ∧
      (inner ℝ P Y) ^ 2 = (1 - (inner ℝ X Y) ^ 2) * u side ^ 2 ∧
      (inner ℝ Q X) ^ 2 = (1 - (inner ℝ X Y) ^ 2) * v side ^ 2 ∧
      inner ℝ P Z = u roof ∧ inner ℝ Q Z = v roof := by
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
  refine ⟨pack a b w, pack c d z, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [normSq_pack, hw]
    ring
  · rw [normSq_pack, hzz]
    ring
  · rw [coupling_pack, hwz]
    ring
  · change (inner ℝ P Y) ^ 2 = (1 - t ^ 2) * a ^ 2
    rw [hsideP.1, ← hss]
    ring
  · change (inner ℝ Q X) ^ 2 = (1 - t ^ 2) * c ^ 2
    rw [hsideQ.1, ← hss]
    ring


abbrev Ambient (I : Type*) := EuclideanSpace ℝ (Option (Coord I))

def rowP (u : Coord I → ℝ) : Option (Coord I) → ℝ
  | none => 0
  | some i => u i

def rowQ (t s : ℝ) (v : Coord I → ℝ) : Option (Coord I) → ℝ
  | none => s * v side
  | some none => -t * v side
  | some (some i) => v (some i)

def vectorP (u : Coord I → ℝ) : Ambient I := WithLp.toLp 2 (rowP u)
def vectorQ (t s : ℝ) (v : Coord I → ℝ) : Ambient I := WithLp.toLp 2 (rowQ t s v)
def vectorX : Ambient I := EuclideanSpace.single none 1
def vectorY (t s : ℝ) : Ambient I :=
  t • vectorX + s • EuclideanSpace.single (some side) 1
def vectorZ : Ambient I := EuclideanSpace.single (some roof) 1

omit [DecidableEq I] in
theorem vectorP_unit (u : Coord I → ℝ) (hu : normSq u = 1) : ‖vectorP u‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit (rowP u)).mp
  simpa [normSq, Fintype.sum_option, rowP] using hu

omit [DecidableEq I] in
theorem vectorQ_unit (t s : ℝ) (hts : t ^ 2 + s ^ 2 = 1)
    (v : Coord I → ℝ) (hv : normSq v = 1) : ‖vectorQ t s v‖ = 1 := by
  apply (normSq_one_iff_euclidean_unit (rowQ t s v)).mp
  simp only [normSq, Fintype.sum_option, rowQ]
  have hnorm : v side ^ 2 + ∑ i : Option I, v (some i) ^ 2 = 1 := by
    simpa only [normSq, Fintype.sum_option, side] using hv
  rw [Fintype.sum_option] at hnorm
  have hh := congrArg (fun q : ℝ => q * v side ^ 2) hts
  nlinarith

theorem vectorX_unit : ‖(vectorX : Ambient I)‖ = 1 := by simp [vectorX]
theorem vectorZ_unit : ‖(vectorZ : Ambient I)‖ = 1 := by simp [vectorZ]

theorem vectorY_unit (t s : ℝ) (hts : t ^ 2 + s ^ 2 = 1) : ‖(vectorY t s : Ambient I)‖ = 1 := by
  have hb : ‖(EuclideanSpace.single (some side) 1 : Ambient I)‖ = 1 := by simp
  have ho : inner ℝ (vectorX : Ambient I) (EuclideanSpace.single (some side) 1) = 0 := by
    simp [vectorX, EuclideanSpace.inner_single_left]
  exact C4Gram.c4Rotation_unit (vectorX : Ambient I) (EuclideanSpace.single (some side) 1)
    t s vectorX_unit hb ho hts 1

theorem vector_entries (t s : ℝ) (u v : Coord I → ℝ) :
    inner ℝ (vectorP u) (vectorQ t s v) = coupling (couplingDiagonal t) u v ∧
    inner ℝ (vectorP u) (vectorY t s) = s * u side ∧
    inner ℝ (vectorQ t s v) vectorX = s * v side ∧
    inner ℝ (vectorX : Ambient I) (vectorY t s) = t ∧
    inner ℝ (vectorP u) vectorZ = u roof ∧
    inner ℝ (vectorQ t s v) vectorZ = v roof := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [vectorP, vectorQ, EuclideanSpace.inner_toLp_toLp, dotProduct, rowP, rowQ,
      coupling, couplingDiagonal, Fintype.sum_option, side, mul_comm]
    ring
  · simp [vectorY, vectorP, vectorX, rowP, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, side]
  · simp [vectorQ, vectorX, rowQ, EuclideanSpace.inner_single_right]
  · simp [vectorY, vectorX, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_left, side]
  · simp [vectorP, vectorZ, rowP, EuclideanSpace.inner_single_right]
  · simp [vectorQ, vectorZ, rowQ, roof, EuclideanSpace.inner_single_right]

theorem vector_nonedges (t s : ℝ) (u v : Coord I → ℝ) :
    inner ℝ (vectorP u) vectorX = 0 ∧
    inner ℝ (vectorQ t s v) (vectorY t s) = 0 ∧
    inner ℝ (vectorX : Ambient I) vectorZ = 0 ∧
    inner ℝ (vectorY t s : Ambient I) vectorZ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vectorP, vectorX, rowP, EuclideanSpace.inner_single_right]
  · simp [vectorQ, vectorY, vectorX, rowQ, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, side]
    ring
  · simp [vectorX, vectorZ, EuclideanSpace.inner_single_left]
  · simp [vectorY, vectorX, vectorZ, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, side, roof]

def coordinateFamily (t s : ℝ) (u v : Coord I → ℝ) : Fin 5 → Ambient I :=
  ![vectorP u, vectorQ t s v, vectorX, vectorY t s, vectorZ]

def coordinateMatrix (t s : ℝ) (u v : Coord I → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.gram ℝ (coordinateFamily t s u v)

theorem coordinateMatrix_supported (t s : ℝ) (hts : t ^ 2 + s ^ 2 = 1)
    (u v : Coord I → ℝ) (hu : normSq u = 1) (hv : normSq v = 1) :
    SupportedCorrelation house (coordinateMatrix t s u v) := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    have hnorm : ‖coordinateFamily t s u v i‖ = 1 := by
      fin_cases i
      · exact vectorP_unit u hu
      · exact vectorQ_unit t s hts v hv
      · exact vectorX_unit
      · exact vectorY_unit t s hts
      · exact vectorZ_unit
    simp only [coordinateMatrix, Matrix.gram_apply, real_inner_self_eq_norm_sq, hnorm, one_pow]
  · intro i j hij hn
    obtain ⟨h02, h13, h24, h34⟩ := vector_nonedges t s u v
    have h20 : inner ℝ (vectorX : Ambient I) (vectorP u) = 0 := by rw [real_inner_comm, h02]
    have h31 : inner ℝ (vectorY t s : Ambient I) (vectorQ t s v) = 0 := by rw [real_inner_comm, h13]
    have h42 : inner ℝ (vectorZ : Ambient I) vectorX = 0 := by rw [real_inner_comm, h24]
    have h43 : inner ℝ (vectorZ : Ambient I) (vectorY t s) = 0 := by rw [real_inner_comm, h34]
    fin_cases i <;> fin_cases j <;>
      simp_all [house, coordinateMatrix, Matrix.gram_apply, coordinateFamily]

end

end UnifiedPSD.HouseWeightedCoordinates
