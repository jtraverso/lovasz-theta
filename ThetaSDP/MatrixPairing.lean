module

public import ThetaSDP.Primal

/-! Reusable real-matrix pairing and a quantitative PSD perturbation lemma. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

def pairing (A X : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, A i j * X i j

theorem pairing_add_left (A B X : Matrix V V ℝ) :
    pairing (A + B) X = pairing A X + pairing B X := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

theorem pairing_sub_left (A B X : Matrix V V ℝ) :
    pairing (A - B) X = pairing A X - pairing B X := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

theorem pairing_smul_left (a : ℝ) (A X : Matrix V V ℝ) :
    pairing (a • A) X = a * pairing A X := by
  simp [pairing, mul_assoc, Finset.mul_sum]

theorem pairing_smul_right (a : ℝ) (A X : Matrix V V ℝ) :
    pairing A (a • X) = a * pairing A X := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul]
  simp_rw [show ∀ x y : ℝ, x * (a*y) = a*(x*y) from fun x y => by ring,
    ← Finset.mul_sum]

theorem pairing_one_left [DecidableEq V] (X : Matrix V V ℝ) :
    pairing 1 X = X.trace := by
  unfold pairing Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply]

theorem pairing_allOnes_left (X : Matrix V V ℝ) :
    pairing allOnes X = objective X := by
  simp [pairing, allOnes, objective]

theorem pairing_transpose_left (A X : Matrix V V ℝ) (hX : X.IsHermitian) :
    pairing Aᵀ X = pairing A X := by
  unfold pairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : X j i = X i j := by simpa using hX.apply i j
  simp only [Matrix.transpose_apply, he]

theorem pairing_vecMulVec (A : Matrix V V ℝ) (v : V → ℝ) :
    pairing A (Matrix.vecMulVec v v) = v ⬝ᵥ (A *ᵥ v) := by
  simp only [pairing, Matrix.vecMulVec, Matrix.of_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem objective_add (X Y : Matrix V V ℝ) :
    objective (X + Y) = objective X + objective Y := by
  simp [objective, Finset.sum_add_distrib]

/-- An entrywise perturbation bound sufficient for PSD.
No eigenvalue continuity or strict feasibility theorem is needed. -/
theorem psd_diagonal_add_of_entry_bound [DecidableEq V] {c δ : ℝ}
    (hδ : 0 ≤ δ) (hc : δ * (Fintype.card V : ℝ) ≤ c)
    {Z : Matrix V V ℝ} (hZ : Z.IsHermitian)
    (hbound : ∀ i j, |Z i j| ≤ δ) :
    (c • (1 : Matrix V V ℝ) + Z).PosSemidef := by
  classical
  have hc0 : 0 ≤ c := (mul_nonneg hδ (by positivity)).trans hc
  have hHerm : (c • (1 : Matrix V V ℝ) + Z).IsHermitian :=
    ((Matrix.PosSemidef.one : (1 : Matrix V V ℝ).PosSemidef).smul hc0).isHermitian.add hZ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, ?_⟩
  intro v
  rw [star_trivial, ← pairing_vecMulVec, pairing_add_left, pairing_smul_left, pairing_one_left]
  have htrace : (Matrix.vecMulVec v v).trace = ∑ i, v i ^ 2 := by
    simp [Matrix.trace, Matrix.vecMulVec, pow_two]
  rw [htrace]
  have hterm (i j : V) :
      (-δ / 2) * (v i ^ 2 + v j ^ 2) ≤ Z i j * (v i * v j) := by
    have hp : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hab := mul_le_mul (hbound i j) hp (abs_nonneg _) hδ
    have hlo := neg_abs_le (Z i j * (v i * v j))
    rw [abs_mul] at hlo
    nlinarith only [hab, hlo]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun j _ => hterm i j))
  have hleft : (∑ i : V, ∑ j : V, (-δ / 2) * (v i ^ 2 + v j ^ 2)) =
      -(δ * (Fintype.card V : ℝ)) * ∑ i : V, v i ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hleft] at hsum
  have hsum' : -(δ * (Fintype.card V : ℝ)) * (∑ i : V, v i ^ 2) ≤
      pairing Z (Matrix.vecMulVec v v) := by
    simpa [pairing, Matrix.vecMulVec] using hsum
  have hmul := mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset V)) => sq_nonneg (v i))
  linarith only [hsum', hmul]

end ThetaSDP
