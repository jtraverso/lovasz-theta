module

public import ThetaSDP.CompatibleReserves

/-! Completion-to-dual bound. A compatible reserve produces a common
diagonal witness for every sign pattern; testing the sparse PSD slack
on the opposite signs turns the trace budget into an l1 estimate. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any trace-B completion of every unit edge request bounds the l1 norm
of a sparse PSD correction. Only the signs opposite to Y are needed. -/
theorem correction_l1_of_unit_completion (G : SimpleGraph V)
    (Y : Matrix V V ℝ) (a B : ℝ)
    (hYH : Y.IsHermitian)
    (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hcomp : ∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace=B ∧
        ∀ i j, G.Adj i j → X i j=T i j) :
    (∑ i,∑ j,|Y i j|)≤a*B := by
  classical
  let T : Matrix V V ℝ := fun i j => if 0≤Y i j then -1 else 1
  have hT : T.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    have hs : Y j i=Y i j := by simpa using hYH.apply i j
    simp [T,hs]
  have ht (i j : V) (_ : G.Adj i j) : |T i j|≤1 := by
    by_cases he : 0≤Y i j <;> simp [T,he]
  obtain ⟨X,hX,htr,hXe⟩ := hcomp T hT ht
  have he (i j : V) : Y i j*X i j= -|Y i j| := by
    by_cases hj : G.Adj i j
    · rw [hXe i j hj]
      by_cases hs : 0≤Y i j
      · simp [T,hs,abs_of_nonneg hs]
      · simp [T,hs,abs_of_neg (lt_of_not_ge hs)]
    · simp [hY i j hj]
  have hpair : pairing Y X= -(∑ i,∑ j,|Y i j|) := by
    unfold pairing
    simp_rw [he,Finset.sum_neg_distrib]
  have hh : 0≤pairing (a • (1 : Matrix V V ℝ)+Y) X :=
    objective_nonneg (hp.hadamard hX)
  rw [pairing_add_left,pairing_smul_left,pairing_one_left,htr,hpair] at hh
  linarith only [hh]

/-- Arbitrary compatible splits: the same budget bounds every supported
PSD correction. This is valid even for graphs containing triangles
provided each local leaf support is independent. -/
theorem compatible_split_dual_l1 (G : SimpleGraph V)
    (W Y : Matrix V V ℝ) (a : ℝ)
    (hW : ∀ i j, 0≤W i j) (hdiag : ∀ i, W i i=0)
    (hcover : ∀ i j, G.Adj i j → 1≤W i j+W j i)
    (hcompat : ∀ i j k, G.Adj j k → j≠i → k≠i → W i j=0 ∨ W i k=0)
    (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0) :
    (∑ i,∑ j,|Y i j|)≤2*a*(∑ i,Real.sqrt (∑ j,(W i j)^2)) := by
  have hYH : Y.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    have h := hp.isHermitian.apply i j
    rw [star_trivial] at h
    change a*(1 : Matrix V V ℝ) j i+Y j i =
      a*(1 : Matrix V V ℝ) i j+Y i j at h
    have hI : (1 : Matrix V V ℝ) j i=(1 : Matrix V V ℝ) i j := by
      by_cases hij : i=j
      · subst j
        rfl
      · simp [Matrix.one_apply,hij,Ne.symm hij]
    rw [hI] at h
    linarith
  obtain ⟨d,hd,hcomp⟩ := compatible_star_box_completion G W hW hdiag hcompat
  have hc : ∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧
        X.trace=2*(∑ i,Real.sqrt (∑ j,(W i j)^2)) ∧
        ∀ i j, G.Adj i j → X i j=T i j := by
    intro T hT ht
    obtain ⟨X,hX,hXd,hXe⟩ := hcomp T hT (fun i j he => (ht i j he).trans (hcover i j he))
    refine ⟨X,hX,?_,hXe⟩
    change (∑ j : V,X j j)=_
    simp_rw [hXd]
    exact hd
  have h := correction_l1_of_unit_completion G Y a _ hYH hp hY hc
  convert h using 1 <;> ring

theorem triangleFree_split_dual_l1 (G : SimpleGraph V)
    (W Y : Matrix V V ℝ) (a : ℝ)
    (hW : ∀ i j, 0≤W i j)
    (hsupp : ∀ i j, ¬G.Adj i j → W i j=0)
    (hcover : ∀ i j, G.Adj i j → 1≤W i j+W j i)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k)
    (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0) :
    (∑ i,∑ j,|Y i j|)≤2*a*(∑ i,Real.sqrt (∑ j,(W i j)^2)) := by
  apply compatible_split_dual_l1 G W Y a hW (fun i => hsupp i i G.irrefl) hcover _ hp hY
  intro i j k he _ _
  by_cases hij : G.Adj i j
  · by_cases hik : G.Adj i k
    · exact False.elim (htri i j k hij hik he)
    · exact Or.inr (hsupp i k hik)
  · exact Or.inl (hsupp i j hij)

/-- Specialization to every feasible optimal theta correction. -/
theorem theta_dual_l1_star_split [Nonempty V] (G : SimpleGraph V)
    (W Y : Matrix V V ℝ)
    (hW : ∀ i j, 0≤W i j)
    (hsupp : ∀ i j, ¬G.Adj i j → W i j=0)
    (hcover : ∀ i j, G.Adj i j → 1≤W i j+W j i)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hp : (theta G • (1 : Matrix V V ℝ)-allOnes+Y).PosSemidef) :
    (∑ i,∑ j,|Y i j|)≤2*theta G*(∑ i,Real.sqrt (∑ j,(W i j)^2)) := by
  have h := hp.add (posSemidef_allOnes : (allOnes : Matrix V V ℝ).PosSemidef)
  have he : theta G • (1 : Matrix V V ℝ)-allOnes+Y+allOnes =
      theta G • (1 : Matrix V V ℝ)+Y := by abel
  rw [he] at h
  exact triangleFree_split_dual_l1 G W Y (theta G) hW hsupp hcover htri h hY

end ThetaSDP
