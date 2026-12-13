import RationalMatrixEntries

/-! # Rational normalized squares without extracting square roots

The supported correlation matrix is used only to prove realizability.
Its squared entries are evaluated directly from the rational PSD piece.
-/

namespace UnifiedPSD.RationalNormalization

open GraphNormalization RationalMatrixEntries

variable {V : Type*} [Fintype V] [DecidableEq V]

def normalizedSquares (Q : Matrix V V ℚ) : Matrix V V ℚ :=
  fun u v => if u = v then 1 else Q u v ^ 2 / (Q u u * Q v v)

theorem normalizedMatrix_square (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (u v : V) :
    (normalizedMatrix M u v) ^ 2 =
      if u = v then 1 else (M u v) ^ 2 / (M u u * M v v) := by
  by_cases huv : u = v
  · subst v
    simp [normalizedMatrix_diag M hM]
  · rw [ite_eq_right huv, normalizedMatrix_entry M huv]
    simp only [mul_pow, inv_pow, Real.sq_sqrt hM.diag_nonneg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem normalizedMatrix_square_cast (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (Q : Matrix V V ℚ) (hQ : ∀ u v, M u v = (Q u v : ℝ)) (u v : V) :
    (normalizedMatrix M u v) ^ 2 = (normalizedSquares Q u v : ℝ) := by
  rw [normalizedMatrix_square M hM]
  by_cases huv : u = v
  · simp [normalizedSquares, huv]
  · simp [normalizedSquares, huv, hQ]

omit [Fintype V] in
theorem normalizedSquares_zero_boundary (Q : Matrix V V ℚ) {u v : V}
    (huv : u ≠ v) (hzero : Q u u = 0 ∨ Q v v = 0) :
    normalizedSquares Q u v = 0 := by
  rcases hzero with h | h <;> simp [normalizedSquares, huv, h]

omit [Fintype V] in
theorem normalizedSquares_positive_formula (Q : Matrix V V ℚ) {u v : V}
    (huv : u ≠ v) : normalizedSquares Q u v = Q u v ^ 2 / (Q u u * Q v v) := by
  simp [normalizedSquares, huv]

theorem exists_rational_normalized_squares (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (hQ : RationalEntries M) :
    ∃ Q : Matrix V V ℚ, (∀ u v, M u v = (Q u v : ℝ)) ∧
      ∀ u v, (normalizedMatrix M u v) ^ 2 = (normalizedSquares Q u v : ℝ) := by
  obtain ⟨Q, hQ⟩ := hQ.exists_matrix
  exact ⟨Q, hQ, normalizedMatrix_square_cast M hM Q hQ⟩

theorem normalizedMatrix_square_factorization (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (u v : V) :
    (M u v) ^ 2 = M u u * M v v * (normalizedMatrix M u v) ^ 2 := by
  have h := congrArg (fun z : ℝ => z ^ 2) (normalizedMatrix_factorization M hM u v)
  simpa only [mul_pow, Real.sq_sqrt hM.diag_nonneg] using h

end UnifiedPSD.RationalNormalization
