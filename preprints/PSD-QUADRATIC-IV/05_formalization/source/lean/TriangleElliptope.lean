import TriangleRationalOracle
import GraphGramCut

/-!
# The complete 3 by 3 elliptope support oracle

The planar witness bounds all unit vectors in any real inner-product space,
and hence every positive semidefinite correlation matrix of order three.
The maximizing matrix is a Gram matrix in dimension two with rational entries.
-/

namespace UnifiedPSD.TriangleElliptope

open TriangleRationalOracle TriangleSupportScalar GraphGramCut

noncomputable section

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem combined_norm_sq (a b : ℝ) (Y Z : H) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    ‖a • Y + b • Z‖ ^ 2 = radicand a b (inner ℝ Y Z) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy, hz,
    real_inner_comm Z Y]
  unfold radicand
  ring

theorem rational_witness_global {a b c : ℚ} (w : RationalWitness a b c)
    (X Y Z : H) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    (a : ℝ) * inner ℝ X Y + (b : ℝ) * inner ℝ X Z +
      (c : ℝ) * inner ℝ Y Z ≤ (w.value : ℝ) := by
  have ht : inner ℝ Y Z ∈ Set.Icc (-1) 1 := by
    exact abs_le.mp (by simpa [hy, hz] using abs_real_inner_le_norm Y Z)
  have hlin : (a : ℝ) * inner ℝ X Y + (b : ℝ) * inner ℝ X Z ≤
      ‖(a : ℝ) • Y + (b : ℝ) • Z‖ := by
    have h := (le_abs_self (inner ℝ X ((a : ℝ) • Y + (b : ℝ) • Z))).trans
      (abs_real_inner_le_norm X ((a : ℝ) • Y + (b : ℝ) • Z))
    simpa [inner_add_right, inner_smul_right, hx, mul_comm] using h
  have hm := w.scalar_maximal (inner ℝ Y Z) ht
  rw [← combined_norm_sq a b Y Z hy hz, Real.sqrt_sq (norm_nonneg _)] at hm
  linarith

end Inner

def planeVector (p : PlaneUnit.Vec) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

theorem planeVector_inner (p q : PlaneUnit.Vec) :
    inner ℝ (planeVector p) (planeVector q) = PlaneUnit.dot p q := by
  simp [planeVector, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Fin.sum_univ_two, PlaneUnit.dot, mul_comm]

def witnessVectors {a b c : ℚ} (w : RationalWitness a b c) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![planeVector w.x, planeVector w.y, planeVector w.z]

def witnessMatrix {a b c : ℚ} (w : RationalWitness a b c) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.gram ℝ (witnessVectors w)

theorem witnessMatrix_psd {a b c : ℚ} (w : RationalWitness a b c) :
    (witnessMatrix w).PosSemidef := Matrix.posSemidef_gram ℝ _

theorem witnessMatrix_diagonal {a b c : ℚ} (w : RationalWitness a b c) (i : Fin 3) :
    witnessMatrix w i i = 1 := by
  have hx := w.x_unit
  have hy := w.y_unit
  have hz := w.z_unit
  dsimp [PlaneUnit.Unit] at hx hy hz
  fin_cases i
  · change inner ℝ (planeVector w.x) (planeVector w.x) = 1
    rw [planeVector_inner]
    simpa [PlaneUnit.dot, pow_two] using hx
  · change inner ℝ (planeVector w.y) (planeVector w.y) = 1
    rw [planeVector_inner]
    simpa [PlaneUnit.dot, pow_two] using hy
  · change inner ℝ (planeVector w.z) (planeVector w.z) = 1
    rw [planeVector_inner]
    simpa [PlaneUnit.dot, pow_two] using hz

theorem witnessMatrix_entries {a b c : ℚ} (w : RationalWitness a b c) :
    witnessMatrix w 0 1 = (w.r : ℝ) ∧
    witnessMatrix w 0 2 = (w.s : ℝ) ∧
    witnessMatrix w 1 2 = (w.t : ℝ) := by
  simpa [witnessMatrix, Matrix.gram_apply, witnessVectors, planeVector_inner] using
    And.intro w.xy (And.intro w.xz w.yz)

/-- Every rational linear objective on the full order-three elliptope has a
rational maximizing correlation matrix realized in the real plane. -/
theorem rational_elliptope_maximum (a b c : ℚ) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℚ, ∃ q : ℚ,
      Matrix.PosSemidef (fun i j => (Q i j : ℝ)) ∧ (∀ i, Q i i = 1) ∧
      (a : ℝ) * Q 0 1 + (b : ℝ) * Q 0 2 + (c : ℝ) * Q 1 2 = (q : ℝ) ∧
      ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R.PosSemidef → (∀ i, R i i = 1) →
        (a : ℝ) * R 0 1 + (b : ℝ) * R 0 2 + (c : ℝ) * R 1 2 ≤ (q : ℝ) := by
  obtain ⟨w⟩ := exists_rational_witness a b c
  let Q : Matrix (Fin 3) (Fin 3) ℚ := !![1, w.r, w.s; w.r, 1, w.t; w.s, w.t, 1]
  have hQR : (fun i j => (Q i j : ℝ)) = witnessMatrix w := by
    have he := witnessMatrix_entries w
    have hd := witnessMatrix_diagonal w
    have hs := (witnessMatrix_psd w).isHermitian
    have hsym (i j : Fin 3) : witnessMatrix w i j = witnessMatrix w j i := by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) hs.eq
      simpa using h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, he.1, he.2.1, he.2.2, hd, hsym 1 0, hsym 2 0, hsym 2 1]
  refine ⟨Q, w.value, hQR ▸ witnessMatrix_psd w, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Q]
  · have h := w.attained
    unfold triangleObjective at h
    rw [w.xy, w.xz, w.yz] at h
    simpa [Q] using h
  · intro R hR hdiag
    obtain ⟨U, rfl⟩ := exists_gram_realization R hR
    have hn (i : Fin 3) : ‖U i‖ = 1 := by
      have h := hdiag i
      rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (U i)]
    exact rational_witness_global w (U 0) (U 1) (U 2) (hn 0) (hn 1) (hn 2)

end

end UnifiedPSD.TriangleElliptope
