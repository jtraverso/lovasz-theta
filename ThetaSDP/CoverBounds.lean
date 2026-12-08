module

public import ThetaSDP.SparseBounds

/-! A fractional vertex cover certifies a global l1 bound from local row
bounds, without trusting an external linear programming solver. -/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped BigOperators

namespace ThetaSDP

variable {V : Type*} [Fintype V]

/-- Weighted cover certificate for every symmetric edge-supported matrix.
No positivity, triangle-freeness or decidability of the graph is needed. -/
theorem supported_symm_l1_le_fractional_cover (G : SimpleGraph V)
    (Y : Matrix V V ℝ) (r u : V → ℝ)
    (hsym : ∀ i j, Y i j = Y j i)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hr : ∀ i, (∑ j, |Y i j|) ≤ r i)
    (hu : ∀ i, 0 ≤ u i)
    (hcover : ∀ i j, G.Adj i j → 1 ≤ u i+u j) :
    (∑ i,∑ j, |Y i j|) ≤ 2 * ∑ i, u i*r i := by
  classical
  have ht (i j : V) : |Y i j| ≤ (u i+u j)*|Y i j| := by
    by_cases he : G.Adj i j
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcover i j he)
        (abs_nonneg (Y i j))
    · simp [hY i j he]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => ht i j))
  have hswap : (∑ i : V, ∑ j : V, u j*|Y i j|) =
      ∑ i : V, ∑ j : V, u i*|Y i j| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  simp_rw [add_mul, Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  have hrow : (∑ i : V, ∑ j : V, u i*|Y i j|) ≤ ∑ i : V,u i*r i := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i) (hu i)
  linarith only [hsum,hrow]

/-- Triangle-free theta certificates admit the fractional-cover bound.
The weight vector is a certificate and may come from any solver. -/
theorem theta_dual_l1_fractional_cover (G : SimpleGraph V)
    [DecidableEq V] [Nonempty V] [DecidableRel G.Adj]
    (Y : Matrix V V ℝ) (u : V → ℝ)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hp : (theta G • (1 : Matrix V V ℝ)-allOnes+Y).PosSemidef)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k)
    (hu : ∀ i, 0 ≤ u i) (hcover : ∀ i j, G.Adj i j → 1 ≤ u i+u j) :
    (∑ i,∑ j, |Y i j|) ≤
      2 * theta G * ∑ i, u i*Real.sqrt (G.degree i : ℝ) := by
  have h := hp.add (posSemidef_allOnes : (allOnes : Matrix V V ℝ).PosSemidef)
  have he : theta G • (1 : Matrix V V ℝ)-allOnes+Y+allOnes =
      theta G • (1 : Matrix V V ℝ)+Y := by abel
  rw [he] at h
  have hsym (i j : V) : Y i j=Y j i := by
    have hh := h.isHermitian.apply i j
    rw [star_trivial] at hh
    change theta G*(1 : Matrix V V ℝ) j i+Y j i =
      theta G*(1 : Matrix V V ℝ) i j+Y i j at hh
    have hI : (1 : Matrix V V ℝ) j i=(1 : Matrix V V ℝ) i j := by
      by_cases hij : i=j
      · subst j
        rfl
      · simp [Matrix.one_apply,hij,Ne.symm hij]
    rw [hI] at hh
    linarith
  have ht : 0 ≤ theta G := zero_le_one.trans (one_le_theta G)
  have hb := supported_symm_l1_le_fractional_cover G Y
    (fun i => theta G*Real.sqrt (G.degree i : ℝ)) u hsym hY
    (fun i => sparse_psd_row_l1_le G Y (theta G) ht h hY i (htri i)) hu hcover
  have hsum : (∑ i : V,u i*(theta G*Real.sqrt (G.degree i : ℝ))) =
      theta G*∑ i : V,u i*Real.sqrt (G.degree i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum] at hb
  simpa only [mul_assoc] using hb

end ThetaSDP
