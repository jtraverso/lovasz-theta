module

public import ThetaSDP.IndexedReserves

/-! Exact duality for the trace budget of arbitrary free edge
completions. The diagonal may depend on the request. In contrast, the
compatible reserve construction produces a single common diagonal. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The projection retains only the ordered edge coordinates. -/
def completionEdgeMask (G : SimpleGraph V) (X : Matrix V V ℝ) : V → V → ℝ := by
  classical
  exact fun i j => if G.Adj i j then X i j else 0

theorem completionEdgeMask_continuous (G : SimpleGraph V) :
    Continuous (completionEdgeMask G : Matrix V V ℝ → V → V → ℝ) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases he : G.Adj i j
  · simpa [completionEdgeMask,he] using (continuous_id.matrix_elem i j)
  · simpa [completionEdgeMask,he] using (continuous_const : Continuous (fun _ : Matrix V V ℝ => (0 : ℝ)))

/-- The trace-one projection is compact and convex, including all
nonedge and diagonal zero coordinates. -/
def completionProjection (G : SimpleGraph V) : Set (V → V → ℝ) :=
  completionEdgeMask G '' feasibleSet (⊥ : SimpleGraph V)

theorem completionProjection_compact (G : SimpleGraph V) :
    IsCompact (completionProjection G) :=
  (feasible_isCompact (⊥ : SimpleGraph V)).image (completionEdgeMask_continuous G)

theorem completionProjection_convex (G : SimpleGraph V) :
    Convex ℝ (completionProjection G) := by
  classical
  intro u hu v hv a b ha hb hab
  obtain ⟨X,hX,rfl⟩ := hu
  obtain ⟨Y,hY,rfl⟩ := hv
  refine ⟨a • X+b • Y,⟨(hX.1.smul ha).add (hY.1.smul hb),?_,?_⟩,?_⟩
  · rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
      hX.2.1,hY.2.1,mul_one,mul_one,hab]
  · intro i j he
    exact False.elim he
  · funext i j
    by_cases he : G.Adj i j <;> simp [completionEdgeMask,he]

/-- Expand a functional on the ordered edge projection in matrix form. -/
theorem completionMask_functional_pairing (G : SimpleGraph V)
    (f : StrongDual ℝ (V → V → ℝ)) (X : Matrix V V ℝ) :
    f (completionEdgeMask G X)=pairing
      (fun i j => if G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ))) else 0) X := by
  classical
  let u := completionEdgeMask G X
  have hu : u = ∑ i : V, ∑ j : V, u i j • Pi.single i (Pi.single j (1:ℝ)) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Pi.single_apply]
      · intro j _ hj
        simp [Pi.single_apply, hj, Ne.symm hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Pi.single_apply, hi, Ne.symm hi]
    · simp
  change f u = _
  conv_lhs => rw [hu]
  simp only [map_sum,map_smul,smul_eq_mul]
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : G.Adj i j
  · simp [u,completionEdgeMask,he,mul_comm]
  · simp [u,completionEdgeMask,he]

/-- Every nonzero positive trace budget covers all unit edge requests
exactly when it bounds every normalized sparse PSD correction.
This is a characterization, not only a sufficient construction. -/
theorem free_completion_budget_iff_sparse_l1 [Nonempty V]
    (G : SimpleGraph V) (B : ℝ) (hB : 0<B) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace=B ∧
        ∀ i j, G.Adj i j → X i j=T i j) ↔
    (∀ Y : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → Y i j=0) →
      ((1 : Matrix V V ℝ)+Y).PosSemidef →
        (∑ i,∑ j,|Y i j|)≤B) := by
  classical
  constructor
  · intro hcomp Y hY hp
    have hYH : Y.IsHermitian := edgeCorrection_hermitian 0 Y 1
      Matrix.isHermitian_zero (by simpa using hp)
    simpa using correction_l1_of_unit_completion G Y 1 B hYH
      (by simpa using hp) hY hcomp
  · intro hnorm T hT ht
    let T' : Matrix V V ℝ := B⁻¹ • T
    by_cases hm : completionEdgeMask G T' ∈ completionProjection G
    · obtain ⟨X,hX,hXe⟩ := hm
      refine ⟨B • X,hX.1.smul hB.le,?_,?_⟩
      · rw [Matrix.trace_smul,smul_eq_mul,hX.2.1,mul_one]
      · intro i j he
        have h := congrFun (congrFun hXe i) j
        change completionEdgeMask G X i j = completionEdgeMask G T' i j at h
        simp only [completionEdgeMask,he,if_true,T',Matrix.smul_apply,smul_eq_mul] at h
        change B*X i j=T i j
        rw [h,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]
    · obtain ⟨f,u,hsep,hstrict⟩ := geometric_hahn_banach_closed_point
        (completionProjection_convex G) (completionProjection_compact G).isClosed hm
      obtain ⟨X0,h0,_⟩ := exists_feasible_unit G
      have hzero : (0 : V → V → ℝ) ∈ completionProjection G := by
        refine ⟨X0,⟨h0.1,h0.2.1,fun _ _ h => False.elim h⟩,?_⟩
        funext i j
        by_cases he : G.Adj i j <;> simp [completionEdgeMask,he,h0.2.2]
      have hu : 0<u := by simpa using hsep 0 hzero
      let C : Matrix V V ℝ := fun i j =>
        if G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ))) else 0
      let D : Matrix V V ℝ := (1/2 : ℝ) • (C+Cᵀ)
      have hD (X : Matrix V V ℝ) (hX : X.IsHermitian) :
          f (completionEdgeMask G X)=pairing D X := by
        rw [completionMask_functional_pairing]
        change pairing C X=pairing D X
        rw [show D=(1/2 : ℝ) • (C+Cᵀ) from rfl,
          pairing_smul_left,pairing_add_left,pairing_transpose_left C X hX]
        ring
      have hDs (i j : V) : D i j=D j i := by
        change (1/2 : ℝ)*(C i j+C j i)=(1/2)*(C j i+C i j)
        ring
      have hS (i j : V) (he : ¬G.Adj i j) : D i j=0 := by
        have he' : ¬G.Adj j i := fun h => he h.symm
        change (1/2 : ℝ)*(C i j+C j i)=0
        have hci : C i j=0 := if_neg he
        have hcj : C j i=0 := if_neg he'
        rw [hci,hcj,add_zero,mul_zero]
      have hHerm : (u • (1 : Matrix V V ℝ)-D).IsHermitian := by
        apply Matrix.IsHermitian.ext
        intro i j
        rw [star_trivial]
        change u*(1 : Matrix V V ℝ) j i-D j i =
          u*(1 : Matrix V V ℝ) i j-D i j
        rw [hDs j i]
        by_cases he : i=j
        · subst j
          rfl
        · simp [Matrix.one_apply,he,Ne.symm he]
      have hPSD : (u • (1 : Matrix V V ℝ)-D).PosSemidef := by
        apply psd_of_nonneg_on_trace_one hHerm
        intro X hX htr
        have hx : completionEdgeMask G X ∈ completionProjection G :=
          ⟨X,⟨hX,htr,fun _ _ h => False.elim h⟩,rfl⟩
        have h := hsep _ hx
        rw [hD X hX.isHermitian] at h
        rw [pairing_sub_left,pairing_smul_left,pairing_one_left,htr,mul_one]
        linarith
      let Y : Matrix V V ℝ := (-u⁻¹) • D
      have hY (i j : V) (he : ¬G.Adj i j) : Y i j=0 := by
        simp [Y,hS i j he]
      have hy : ((1 : Matrix V V ℝ)+Y).PosSemidef := by
        have h := hPSD.smul (inv_nonneg.mpr hu.le)
        have he : u⁻¹ • (u • (1 : Matrix V V ℝ)-D) = 1+Y := by
          rw [smul_sub,smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
          simp [Y,neg_smul,sub_eq_add_neg]
        rwa [he] at h
      have hb := hnorm Y hY hy
      have hDY : D=(-u) • Y := by
        rw [show Y=(-u⁻¹) • D from rfl,smul_smul]
        simp [hu.ne']
      have hsum : pairing D T≤u*(∑ i,∑ j,|Y i j|) := by
        rw [hDY]
        unfold pairing
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        change (-u*Y i j)*T i j≤u*|Y i j|
        by_cases he : G.Adj i j
        · have hh : -(Y i j*T i j)≤|Y i j| := by
            have hh := neg_abs_le (Y i j*T i j)
            rw [abs_mul] at hh
            have ht' := mul_le_mul_of_nonneg_left (ht i j he) (abs_nonneg (Y i j))
            linarith only [hh,ht']
          have hh' := mul_le_mul_of_nonneg_left hh hu.le
          nlinarith only [hh']
        · simp [hY i j he]
      have hT' : T'.IsHermitian := by
        apply Matrix.IsHermitian.ext
        intro i j
        rw [star_trivial]
        change B⁻¹*T j i=B⁻¹*T i j
        rw [show T j i=T i j by simpa using hT.apply i j]
      rw [hD T' hT',show T'=B⁻¹ • T from rfl,pairing_smul_right] at hstrict
      have hh : pairing D T≤u*B := hsum.trans (mul_le_mul_of_nonneg_left hb hu.le)
      have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hB.le)
      have he : B⁻¹*(u*B)=u := by
        rw [mul_comm u B,← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]
      rw [he] at hh'
      linarith only [hh',hstrict]

end ThetaSDP
