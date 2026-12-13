import GraphAllocation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of singular positive semidefinite pieces

The matrix and graph are arbitrary. Zero diagonal entries are proved to
annihilate their row and column. Diagonal rescaling and independent unit
coordinates then produce a supported correlation matrix, with an exact entry
factorization even at zero budgets. No normalization or Gram-realization
hypothesis is supplied by the caller.
-/

open scoped BigOperators
open Matrix

namespace UnifiedPSD.GraphNormalization

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem column_eq_zero_of_diag_eq_zero (M : Matrix V V ℝ)
    (hM : M.PosSemidef) {v : V} (hv : M v v = 0) (u : V) : M u v = 0 := by
  have hz : M *ᵥ Pi.single v (1 : ℝ) = 0 := by
    apply hM.dotProduct_mulVec_zero_iff.mp
    simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul,
      Matrix.col_apply] using hv
  have he := congrFun hz u
  simpa only [Matrix.mulVec_single_one, Pi.zero_apply, Matrix.col_apply] using he

theorem row_eq_zero_of_diag_eq_zero (M : Matrix V V ℝ)
    (hM : M.PosSemidef) {u : V} (hu : M u u = 0) (v : V) : M u v = 0 := by
  have hs : M u v = M v u := by
    have he := congrArg (fun A : Matrix V V ℝ => A v u) hM.isHermitian.eq
    simpa using he
  rw [hs]
  exact column_eq_zero_of_diag_eq_zero M hM hu v

def normalizingDiagonal (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => (Real.sqrt (M v v))⁻¹)

def normalizedMatrix (M : Matrix V V ℝ) : Matrix V V ℝ :=
  normalizingDiagonal M * M * normalizingDiagonal M +
    Matrix.diagonal (fun v => if M v v = 0 then 1 else 0)

theorem normalizedMatrix_posSemidef (M : Matrix V V ℝ) (hM : M.PosSemidef) :
    (normalizedMatrix M).PosSemidef := by
  have hd : (normalizingDiagonal M).conjTranspose = normalizingDiagonal M := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [normalizingDiagonal]
    · simp [normalizingDiagonal, Matrix.diagonal, huv, Ne.symm huv]
  have hfirst := hM.mul_mul_conjTranspose_same (normalizingDiagonal M)
  rw [hd] at hfirst
  apply hfirst.add
  apply Matrix.PosSemidef.diagonal
  intro v
  dsimp
  split <;> norm_num

theorem normalizedMatrix_entry (M : Matrix V V ℝ) {u v : V} (huv : u ≠ v) :
    normalizedMatrix M u v =
      (Real.sqrt (M u u))⁻¹ * M u v * (Real.sqrt (M v v))⁻¹ := by
  simp [normalizedMatrix, normalizingDiagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.add_apply, huv]

theorem normalizedMatrix_diag (M : Matrix V V ℝ) (hM : M.PosSemidef) (v : V) :
    normalizedMatrix M v v = 1 := by
  by_cases hv : M v v = 0
  · simp [normalizedMatrix, normalizingDiagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.add_apply, hv]
  · have hp : 0 < M v v := lt_of_le_of_ne hM.diag_nonneg (Ne.symm hv)
    have hn : Real.sqrt (M v v) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    simp only [normalizedMatrix, normalizingDiagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply_eq,
      ite_eq_right hv, add_zero]
    calc
      (Real.sqrt (M v v))⁻¹ * M v v * (Real.sqrt (M v v))⁻¹ =
          (Real.sqrt (M v v))⁻¹ *
            (Real.sqrt (M v v) * Real.sqrt (M v v)) *
            (Real.sqrt (M v v))⁻¹ := by
        rw [Real.mul_self_sqrt hM.diag_nonneg]
      _ = 1 := by field_simp

theorem normalizedMatrix_factorization (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (u v : V) :
    M u v = Real.sqrt (M u u) * Real.sqrt (M v v) * normalizedMatrix M u v := by
  by_cases hu : M u u = 0
  · rw [row_eq_zero_of_diag_eq_zero M hM hu v, hu]
    simp
  by_cases hv : M v v = 0
  · rw [column_eq_zero_of_diag_eq_zero M hM hv u, hv]
    simp
  have hsu : Real.sqrt (M u u) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne hM.diag_nonneg (Ne.symm hu))).ne'
  have hsv : Real.sqrt (M v v) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne hM.diag_nonneg (Ne.symm hv))).ne'
  by_cases huv : u = v
  · subst v
    rw [normalizedMatrix_diag M hM, mul_one]
    exact (Real.mul_self_sqrt hM.diag_nonneg).symm
  · rw [normalizedMatrix_entry M huv]
    field_simp

theorem normalizedMatrix_supported (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : M.PosSemidef)
    (hzero : ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) :
    GraphAllocation.SupportedCorrelation G (normalizedMatrix M) := by
  refine ⟨normalizedMatrix_posSemidef M hM, normalizedMatrix_diag M hM, ?_⟩
  intro u v huv hnonedge
  rw [normalizedMatrix_entry M huv, hzero u v huv hnonedge]
  simp

/-- The powered entry identity is valid at every zero-diagonal boundary. -/
theorem normalizedMatrix_rpow_factorization (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (r : ℝ) (u v : V) :
    |M u v| ^ r = (M u u) ^ (r / 2) * (M v v) ^ (r / 2) *
      |normalizedMatrix M u v| ^ r := by
  have hroot (a : ℝ) (ha : 0 ≤ a) :
      (Real.sqrt a) ^ r = a ^ (r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
    congr 1
    ring
  rw [normalizedMatrix_factorization M hM u v, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    hroot _ hM.diag_nonneg, hroot _ hM.diag_nonneg]

/-- Every supported PSD matrix, including a singular matrix or the zero
matrix, admits an actual supported-correlation normalization. -/
theorem exists_supported_normalization (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : M.PosSemidef)
    (hzero : ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) :
    ∃ R : Matrix V V ℝ, GraphAllocation.SupportedCorrelation G R ∧
      ∀ u v, M u v = Real.sqrt (M u u) * Real.sqrt (M v v) * R u v := by
  exact ⟨normalizedMatrix M, normalizedMatrix_supported G M hM hzero,
    normalizedMatrix_factorization M hM⟩

end

end UnifiedPSD.GraphNormalization
