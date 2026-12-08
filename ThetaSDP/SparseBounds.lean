module

public import ThetaSDP.GeometricBounds

/-! Use independent neighborhoods to bound the norm of sparse PSD
corrections. The row argument is a rank-one test, not a new SDP. -/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An independent neighborhood gives a Bessel-type bound for the row
of a sparse PSD matrix with constant diagonal. -/
theorem sparse_psd_row_sq_le (G : SimpleGraph V)
    (Y : Matrix V V ℝ) (a : ℝ) (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (i : V) (hind : ∀ j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    (∑ j, (Y i j)^2) ≤ a^2 := by
  classical
  letI : Nonempty V := ⟨i⟩
  let S : Matrix V V ℝ := a • 1+Y
  have hD (j : V) : S j j = a := by
    simp [S,Matrix.one_apply,hY j j G.irrefl]
  have ha : 0 ≤ a := by
    rw [← hD i]
    exact hp.diag_nonneg
  have hsym (j k : V) : Y j k=Y k j := by
    have h := hp.isHermitian.apply j k
    rw [star_trivial] at h
    change a*(1 : Matrix V V ℝ) k j+Y k j =
      a*(1 : Matrix V V ℝ) j k+Y j k at h
    have he : (1 : Matrix V V ℝ) k j=(1 : Matrix V V ℝ) j k := by
      by_cases hij : j=k
      · subst k
        rfl
      · simp [Matrix.one_apply,hij,Ne.symm hij]
    rw [he] at h
    linarith
  by_cases ha' : 0 < a
  · let e : V → ℝ := Pi.single i 1
    let r : V → ℝ := fun j => Y i j
    let v : V → ℝ := a • e-r
    have hvi : v i=a := by simp [v,e,r,hY i i G.irrefl]
    have hvj (j : V) (hj : j≠i) : v j = -Y i j := by
      simp [v,e,r,Pi.single_apply,hj]
    have hYe (j : V) : (Y *ᵥ e) j = Y j i := by
      simp [e,Matrix.mulVec,dotProduct,Pi.single_apply]
    have hYr (j : V) (hj : G.Adj i j) : (Y *ᵥ r) j=0 := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_zero
      intro k _
      change Y j k*r k=0
      by_cases hk : G.Adj i k
      · rw [hY j k (hind j k hj hk),zero_mul]
      · rw [show r k=0 from hY i k hk,mul_zero]
    have hYri : (Y *ᵥ r) i=∑ j,(Y i j)^2 := by
      simp [Matrix.mulVec,dotProduct,r,pow_two]
    have hSv (j : V) : (S *ᵥ v) j =
        a*v j+a*Y j i-(Y *ᵥ r) j := by
      simp only [S,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      have h : (Y *ᵥ v) j = a*Y j i-(Y *ᵥ r) j := by
        simp [v,Matrix.mulVec_sub,Matrix.mulVec_smul,hYe]
      rw [h]
      ring
    have hterm (j : V) : v j*(S *ᵥ v) j =
        if j=i then a*(a*a-∑ k,(Y i k)^2) else 0 := by
      by_cases hj : j=i
      · subst j
        rw [if_pos rfl,hvi,hSv,hvi,hYri,hY i i G.irrefl]
        ring
      · rw [if_neg hj]
        by_cases he : G.Adj i j
        · rw [hSv,hvj j hj,hYr j he,hsym j i]
          ring
        · rw [hvj j hj,hY i j he,neg_zero,zero_mul]
    have hq := hp.dotProduct_mulVec_nonneg v
    change 0 ≤ star v ⬝ᵥ (S *ᵥ v) at hq
    rw [star_trivial,dotProduct] at hq
    simp_rw [hterm] at hq
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hq
    have hh := nonneg_of_mul_nonneg_right hq ha'
    nlinarith only [hh]
  · have hz : a=0 := le_antisymm (le_of_not_gt ha') ha
    have hy (j : V) : Y i j=0 := by
      have h := psd_abs_entry_le_diag_mean hp i j
      change |S i j| ≤ (S i i+S j j)/2 at h
      rw [hD,hD,hz] at h
      have he : S i j=Y i j := by simp [S,hz]
      rw [he] at h
      exact abs_eq_zero.mp (le_antisymm (by linarith only [h]) (abs_nonneg _))
    simp [hy,hz]

/-- The l1 row bound follows from the squared bound and Cauchy--Schwarz. -/
theorem sparse_psd_row_l1_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (i : V) (hind : ∀ j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    (∑ j, |Y i j|) ≤ a*Real.sqrt (G.degree i : ℝ) := by
  classical
  let N := G.neighborFinset i
  have hsum : (∑ j, |Y i j|) = ∑ j ∈ N, |Y i j| := by
    change (∑ j, |Y i j|) = ∑ j ∈ G.neighborFinset i, |Y i j|
    rw [G.neighborFinset_eq_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : G.Adj i j <;> simp [hj,hY]
  have hsq := sparse_psd_row_sq_le G Y a hp hY i hind
  have hsub : (∑ j ∈ N,(Y i j)^2) ≤ ∑ j,(Y i j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq N (fun j => |Y i j|) (fun _ => (1:ℝ))
  have hd : (N.card : ℝ)=(G.degree i : ℝ) := by simp [N,G.card_neighborFinset_eq_degree]
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  rw [hd] at hcs
  have hle : (∑ j ∈ N,|Y i j|)^2 ≤ (G.degree i : ℝ)*a^2 := by
    calc
      _ ≤ (∑ j ∈ N,(Y i j)^2)*(G.degree i : ℝ) := hcs
      _ ≤ a^2*(G.degree i : ℝ) :=
        mul_le_mul_of_nonneg_right (hsub.trans hsq) (by positivity)
      _ = _ := mul_comm _ _
  have hr := Real.sq_sqrt (show 0 ≤ (G.degree i : ℝ) by positivity)
  have hn : 0 ≤ ∑ j ∈ N, |Y i j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hrn : 0 ≤ a*Real.sqrt (G.degree i : ℝ) := mul_nonneg ha (Real.sqrt_nonneg _)
  rw [hsum]
  by_contra! h
  have hmul := mul_pos (sub_pos.mpr h) (show 0 < (∑ j ∈ N, |Y i j|)+
      a*Real.sqrt (G.degree i : ℝ) by linarith)
  have he : (a*Real.sqrt (G.degree i : ℝ))^2 = (G.degree i : ℝ)*a^2 := by
    rw [mul_pow,hr,mul_comm]
  nlinarith only [hle,hmul,he]

/-- Summing over independent neighborhoods improves the elementary edge
count bound for every triangle-free graph. -/
theorem sparse_psd_l1_le_sqrt_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hp : (a • (1 : Matrix V V ℝ)+Y).PosSemidef)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    (∑ i,∑ j,|Y i j|) ≤ a * ∑ i,Real.sqrt (G.degree i : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => sparse_psd_row_l1_le G Y a ha hp hY i (htri i))

/-- In particular, every attained theta correction on a triangle-free
graph satisfies the stronger degree-square-root norm estimate. -/
theorem theta_dual_l1_triangleFree (G : SimpleGraph V) [Nonempty V] [DecidableRel G.Adj]
    (Y : Matrix V V ℝ)
    (hY : ∀ i j, ¬G.Adj i j → Y i j=0)
    (hp : (theta G • (1 : Matrix V V ℝ)-allOnes+Y).PosSemidef)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    (∑ i,∑ j,|Y i j|) ≤ theta G * ∑ i,Real.sqrt (G.degree i : ℝ) := by
  have h := hp.add (posSemidef_allOnes : (allOnes : Matrix V V ℝ).PosSemidef)
  have he : theta G • (1 : Matrix V V ℝ)-allOnes+Y+allOnes =
      theta G • (1 : Matrix V V ℝ)+Y := by abel
  rw [he] at h
  exact sparse_psd_l1_le_sqrt_degrees G Y (theta G)
    (zero_le_one.trans (one_le_theta G)) h hY htri

end ThetaSDP
