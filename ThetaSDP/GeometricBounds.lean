module

public import ThetaSDP.ElementaryBounds

/-! Sharper two-by-two estimates: use Cauchy--Schwarz rather than the
arithmetic mean of the diagonal slack. -/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

/-- Cauchy--Schwarz for entries of an arbitrary PSD matrix. -/
theorem psd_entry_sq_le_diag_product {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (i j : V) : X i j ^ 2 ≤ X i i * X j j := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he (a b : V) : X a b = ∑ k,M k a*M k b := by
    rw [hM]
    simp [Matrix.mul_apply]
  rw [he i j,he i i,he j j]
  simpa [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset V) (fun k => M k i) (fun k => M k j)

/-- The geometric-mean bound implies the arithmetic-mean bound. -/
theorem psd_abs_entry_le_diag_geom {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (i j : V) : |X i j| ≤ Real.sqrt (X i i * X j j) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (psd_entry_sq_le_diag_product hX i j)

theorem diag_geom_le_diag_mean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (a+b)/2 := by
  have hsq := Real.sq_sqrt (mul_nonneg ha hb)
  have hs := Real.sqrt_nonneg (a*b)
  by_contra! h
  have hpos : 0 < Real.sqrt (a*b)+(a+b)/2 := by linarith
  have hprod := mul_pos (sub_pos.mpr h) hpos
  nlinarith only [hsq,hprod,sq_nonneg (a-b)]

/-- A tighter pointwise supported dual correction estimate. -/
theorem edge_dual_abs_entry_geometric (G : SimpleGraph V) (C Y : Matrix V V ℝ)
    [DecidableEq V] (t : ℝ)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hp : (t • (1 : Matrix V V ℝ)-C+Y).PosSemidef)
    (i j : V) (he : G.Adj i j) :
    |Y i j| ≤ |C i j|+Real.sqrt ((t-C i i)*(t-C j j)) := by
  let S : Matrix V V ℝ := t • 1-C+Y
  have hd (a : V) : S a a = t-C a a := by
    simp [S,Matrix.one_apply,hY a a G.irrefl]
  have ho : S i j = Y i j-C i j := by
    simp [S,Matrix.one_apply,he.ne]
    <;> ring
  have h := psd_abs_entry_le_diag_geom (show S.PosSemidef from hp) i j
  rw [hd,hd,ho] at h
  have ht := abs_add_le (Y i j-C i j) (C i j)
  rw [sub_add_cancel] at ht
  linarith

end ThetaSDP
