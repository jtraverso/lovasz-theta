module

public import ThetaSDP.CompletionDuality

/-! Robust fixed-diagonal completion by separation on the compact
trace-one slice. No closed-image assertion about an unbounded cone is
needed. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The projection retains only the ordered edge coordinates. -/
def completionDiagEdgeMask (G : SimpleGraph V) (X : Matrix V V ℝ) : V → V → ℝ := by
  classical
  exact fun i j => if i=j ∨ G.Adj i j then X i j else 0

theorem completionDiagEdgeMask_continuous (G : SimpleGraph V) :
    Continuous (completionDiagEdgeMask G : Matrix V V ℝ → V → V → ℝ) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases he : i=j ∨ G.Adj i j
  · simpa [completionDiagEdgeMask,he] using (continuous_id.matrix_elem i j)
  · simpa [completionDiagEdgeMask,he] using (continuous_const : Continuous (fun _ : Matrix V V ℝ => (0 : ℝ)))

/-- The trace-one projection is compact and convex, including all
nonedge and diagonal zero coordinates. -/
def completionDiagProjection (G : SimpleGraph V) : Set (V → V → ℝ) :=
  completionDiagEdgeMask G '' feasibleSet (⊥ : SimpleGraph V)

theorem completionDiagProjection_compact (G : SimpleGraph V) :
    IsCompact (completionDiagProjection G) :=
  (feasible_isCompact (⊥ : SimpleGraph V)).image (completionDiagEdgeMask_continuous G)

theorem completionDiagProjection_convex (G : SimpleGraph V) :
    Convex ℝ (completionDiagProjection G) := by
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
    by_cases he : i=j ∨ G.Adj i j <;> simp [completionDiagEdgeMask,he]

/-- Expand a functional on the ordered edge projection in matrix form. -/
theorem completionDiagMask_functional_pairing (G : SimpleGraph V)
    (f : StrongDual ℝ (V → V → ℝ)) (X : Matrix V V ℝ) :
    f (completionDiagEdgeMask G X)=pairing
      (fun i j => if i=j ∨ G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ))) else 0) X := by
  classical
  let u := completionDiagEdgeMask G X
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
  by_cases he : i=j ∨ G.Adj i j
  · simp [u,completionDiagEdgeMask,he,mul_comm]
  · simp [u,completionDiagEdgeMask,he]


/-- A partial matrix is completable at positive trace iff all supported
PSD functionals have nonnegative pairing with it. -/
theorem fixed_partial_completion_iff [Nonempty V]
    (G : SimpleGraph V) (T : Matrix V V ℝ) (hT : T.IsHermitian)
    (hB : 0<T.trace) :
    (∃ X : Matrix V V ℝ, X.PosSemidef ∧
      ∀ i j, i=j ∨ G.Adj i j → X i j=T i j) ↔
    (∀ S : Matrix V V ℝ, S.PosSemidef →
      (∀ i j, i≠j → ¬G.Adj i j → S i j=0) → 0≤pairing S T) := by
  classical
  constructor
  · rintro ⟨X,hX,hXe⟩ S hS hsupp
    have he : pairing S T=pairing S X := by
      unfold pairing
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : i=j ∨ G.Adj i j
      · rw [hXe i j he]
      · have hi : i≠j := fun h => he (Or.inl h)
        have hj : ¬G.Adj i j := fun h => he (Or.inr h)
        rw [hsupp i j hi hj,zero_mul,zero_mul]
    rw [he]
    exact objective_nonneg (hS.hadamard hX)
  · intro hpol
    let B := T.trace
    let T' : Matrix V V ℝ := B⁻¹ • T
    by_cases hm : completionDiagEdgeMask G T' ∈ completionDiagProjection G
    · obtain ⟨X,hX,hXe⟩ := hm
      refine ⟨B • X,hX.1.smul hB.le,?_⟩
      intro i j he
      have h := congrFun (congrFun hXe i) j
      change completionDiagEdgeMask G X i j=completionDiagEdgeMask G T' i j at h
      simp only [completionDiagEdgeMask,he,if_true,T',Matrix.smul_apply,smul_eq_mul] at h
      change B*X i j=T i j
      rw [h,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]
    · obtain ⟨f,u,hsep,hstrict⟩ := geometric_hahn_banach_closed_point
        (completionDiagProjection_convex G) (completionDiagProjection_compact G).isClosed hm
      let C : Matrix V V ℝ := fun i j =>
        if i=j ∨ G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ))) else 0
      let D : Matrix V V ℝ := (1/2 : ℝ) • (C+Cᵀ)
      have hD (X : Matrix V V ℝ) (hX : X.IsHermitian) :
          f (completionDiagEdgeMask G X)=pairing D X := by
        rw [completionDiagMask_functional_pairing]
        change pairing C X=pairing D X
        rw [show D=(1/2 : ℝ) • (C+Cᵀ) from rfl,
          pairing_smul_left,pairing_add_left,pairing_transpose_left C X hX]
        ring
      have hDs (i j : V) : D i j=D j i := by
        change (1/2 : ℝ)*(C i j+C j i)=(1/2)*(C j i+C i j)
        ring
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
        have hx : completionDiagEdgeMask G X ∈ completionDiagProjection G :=
          ⟨X,⟨hX,htr,fun _ _ h => False.elim h⟩,rfl⟩
        have h := hsep _ hx
        rw [hD X hX.isHermitian] at h
        rw [pairing_sub_left,pairing_smul_left,pairing_one_left,htr,mul_one]
        linarith
      have hsupp (i j : V) (hne : i≠j) (he : ¬G.Adj i j) :
          (u • (1 : Matrix V V ℝ)-D) i j=0 := by
        have hci : C i j=0 := if_neg (by rintro (h|h); exact hne h; exact he h)
        have hcj : C j i=0 := if_neg (by rintro (h|h); exact hne h.symm; exact he h.symm)
        change u*(1 : Matrix V V ℝ) i j-(1/2 : ℝ)*(C i j+C j i)=0
        simp [Matrix.one_apply,hne,hci,hcj]
      have hT' : T'.IsHermitian := by
        apply Matrix.IsHermitian.ext
        intro i j
        rw [star_trivial]
        change B⁻¹*T j i=B⁻¹*T i j
        rw [show T j i=T i j by simpa using hT.apply i j]
      have ht' : T'.trace=1 := by
        change (B⁻¹ • T).trace=1
        rw [Matrix.trace_smul,smul_eq_mul,show T.trace=B from rfl,inv_mul_cancel₀ hB.ne']
      rw [hD T' hT'] at hstrict
      have hh := hpol _ hPSD hsupp
      rw [pairing_sub_left,pairing_smul_left,pairing_one_left] at hh
      rw [show T'=B⁻¹ • T from rfl,pairing_smul_right] at hstrict
      have hs := mul_le_mul_of_nonneg_left (show pairing D T≤u*B by
        change 0≤u*B-pairing D T at hh
        linarith) (inv_nonneg.mpr hB.le)
      have he : B⁻¹*(u*B)=u := by
        rw [mul_comm u B,← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]
      rw [he] at hs
      linarith only [hstrict,hs]

/-- Pairing with a supported functional separates diagonal and edge terms. -/
theorem supported_pairing_diag_edges (G : SimpleGraph V) (S T : Matrix V V ℝ)
    (hsupp : ∀ i j, i≠j → ¬G.Adj i j → S i j=0) :
    pairing S T=(∑ i,S i i*T i i)+
      ∑ i,∑ j, if G.Adj i j then S i j*T i j else 0 := by
  classical
  unfold pairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_erase_add (Finset.univ : Finset V) (fun j => S i j*T i j)
    (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i,S i j*T i j)=
      ∑ j, if G.Adj i j then S i j*T i j else 0 := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset V)
      (fun j => if G.Adj i j then S i j*T i j else 0) (Finset.mem_univ i)]
    simp only [G.irrefl,if_false,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : G.Adj i j
    · simp [h]
    · simp [h,hsupp i j (Ne.symm (Finset.mem_erase.mp hj).1) h]
  rw [he,add_comm]

/-- Common diagonal criterion: the diagonal must dominate the off-diagonal
absolute mass of every supported PSD test. -/
theorem reserved_diagonal_iff_sparse_psd [Nonempty V]
    (G : SimpleGraph V) (d : V → ℝ) (hd : 0<∑ i,d i) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i,X i i=d i) ∧
        ∀ i j, G.Adj i j → X i j=T i j) ↔
    (∀ S : Matrix V V ℝ, S.PosSemidef →
      (∀ i j, i≠j → ¬G.Adj i j → S i j=0) →
      (∑ i,∑ j, if G.Adj i j then |S i j| else 0)≤∑ i,d i*S i i) := by
  classical
  constructor
  · intro hcomp S hp hsupp
    let T : Matrix V V ℝ := fun i j => if 0≤S i j then -1 else 1
    have hT : T.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      have hs : S j i=S i j := by simpa using hp.isHermitian.apply i j
      simp [T,hs]
    obtain ⟨X,hX,hXd,hXe⟩ := hcomp T hT (fun i j _ => by
      by_cases he : 0≤S i j <;> simp [T,he])
    have h := objective_nonneg (hp.hadamard hX)
    change 0≤pairing S X at h
    rw [supported_pairing_diag_edges G S X hsupp] at h
    simp_rw [hXd] at h
    have he : (∑ i,∑ j, if G.Adj i j then S i j*X i j else 0)=
        -(∑ i,∑ j, if G.Adj i j then |S i j| else 0) := by
      simp_rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : G.Adj i j
      · rw [if_pos hj,if_pos hj,hXe i j hj]
        by_cases hs : 0≤S i j <;> simp [T,hs,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
      · simp [hj]
    rw [he] at h
    have hh : (∑ i,S i i*d i)=∑ i,d i*S i i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh] at h
    linarith
  · intro hpol T hT hTbound
    let U : Matrix V V ℝ := fun i j => if i=j then d i else T i j
    have hU : U.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      by_cases he : i=j
      · subst j
        rfl
      · have h : T j i=T i j := by simpa using hT.apply i j
        simp [U,he,Ne.symm he,h]
    have hUtr : 0<U.trace := by
      change 0<∑ i,U i i
      simpa [U] using hd
    obtain ⟨X,hX,hXe⟩ := (fixed_partial_completion_iff G U hU hUtr).mpr (by
      intro S hS hsupp
      rw [supported_pairing_diag_edges G S U hsupp]
      have hdiag : (∑ i,S i i*U i i)=∑ i,d i*S i i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [U,mul_comm]
      rw [hdiag]
      have he : -(∑ i,∑ j,if G.Adj i j then |S i j| else 0)≤
          ∑ i,∑ j,if G.Adj i j then S i j*U i j else 0 := by
        simp_rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : G.Adj i j
        · rw [if_pos hj,if_pos hj]
          have hu : U i j=T i j := if_neg hj.ne
          rw [hu]
          have ha := neg_abs_le (S i j*T i j)
          rw [abs_mul] at ha
          have hb := mul_le_mul_of_nonneg_left (hTbound i j hj) (abs_nonneg (S i j))
          linarith only [ha,hb]
        · simp [hj]
      linarith only [he,hpol S hS hsupp])
    refine ⟨X,hX,?_,?_⟩
    · intro i
      simpa [U] using hXe i i (Or.inl rfl)
    · intro i j hj
      simpa [U,hj.ne] using hXe i j (Or.inr hj)

end ThetaSDP
