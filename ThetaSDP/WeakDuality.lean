module

public import ThetaSDP.Primal

@[expose] public section

/-! Weak duality via the Schur product, avoiding spectral eigenvalue calculations. -/

noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem theta_le_of_majorant [Nonempty V] {G : SimpleGraph V}
    {t : ℝ} {B : Matrix V V ℝ}
    (hZ : (t • (1 : Matrix V V ℝ) - B).PosSemidef)
    (hB : ∀ i j, ¬ G.Adj i j → B i j = 1) : theta G ≤ t := by
  classical
  apply csSup_le ((feasible_nonempty G).image objective)
  rintro _ ⟨X, hX, rfl⟩
  let Z := (t • (1 : Matrix V V ℝ) - B).hadamard X
  have hnonneg : 0 ≤ objective Z := objective_nonneg (hZ.hadamard hX.1)
  have he (i j : V) : Z i j = t * ((1 : Matrix V V ℝ) i j * X i j) - X i j := by
    change (t * (1 : Matrix V V ℝ) i j - B i j) * X i j = _
    by_cases h : G.Adj i j
    · rw [hX.2.2 i j h]
      ring
    · rw [hB i j h]
      ring
  have hdiag (i : V) : (∑ j, (1 : Matrix V V ℝ) i j * X i j) = X i i := by
    simp [Matrix.one_apply]
  have hs : (∑ i, ∑ j, t * ((1 : Matrix V V ℝ) i j * X i j)) = t := by
    simp_rw [← Finset.mul_sum, hdiag]
    change t * X.trace = t
    rw [hX.2.1, mul_one]
  have hz : objective Z = t - objective X := by
    unfold objective
    simp_rw [he, Finset.sum_sub_distrib]
    rw [hs]
  linarith

end ThetaSDP
