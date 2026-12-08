module

public import ThetaSDP.MatrixPairing
public import ThetaSDP.WeakDuality

/-! Standard cardinality bounds and the rank-one all-ones matrix. -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

theorem posSemidef_allOnes : (allOnes : Matrix V V ℝ).PosSemidef := by
  have he : (allOnes : Matrix V V ℝ) = Matrix.vecMulVec (fun _ : V => (1 : ℝ)) (star (fun _ : V => (1 : ℝ))) := by
    ext i j
    change (1 : ℝ) = 1 * star (1 : ℝ)
    simp
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star (fun _ : V => (1 : ℝ))

theorem objective_allOnes : objective (allOnes : Matrix V V ℝ) = (Fintype.card V : ℝ)^2 := by
  simp [objective, allOnes, pow_two]

theorem theta_le_card [Nonempty V] (G : SimpleGraph V) : theta G ≤ (Fintype.card V : ℝ) := by
  classical
  apply theta_le_of_majorant (B := allOnes)
  · have hHerm : (-(allOnes : Matrix V V ℝ)).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp [allOnes]
    have h := psd_diagonal_add_of_entry_bound (Z := -(allOnes : Matrix V V ℝ))
      (δ := 1) (c := (Fintype.card V : ℝ)) (by norm_num) (by simp) hHerm (by
        intro i j
        simp [allOnes])
    simpa [sub_eq_add_neg] using h
  · intro i j _
    rfl

end ThetaSDP
