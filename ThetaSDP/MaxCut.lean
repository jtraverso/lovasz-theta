module

public import ThetaSDP.MatrixSlater

/-! A second application of attained matrix Slater: the elliptope, and the
Goemans--Williamson SDP with arbitrary symmetric edge weights. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators Matrix.Norms.Elementwise

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def diagonalRow (i : V) : Matrix V V ℝ := Matrix.diagonal (Pi.single i 1)

theorem diagonal_pairing (d : V → ℝ) (X : Matrix V V ℝ) :
    pairing (Matrix.diagonal d) X = ∑ i, d i * X i i := by
  classical
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply]

theorem diagonalRow_pairing (i : V) (X : Matrix V V ℝ) :
    pairing (diagonalRow i) X = X i i := by
  classical
  rw [diagonalRow,diagonal_pairing]
  simp [Pi.single_apply]

theorem diagonalRow_hermitian (i : V) : (diagonalRow i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  rw [star_trivial]
  by_cases he : a=b
  · subst b
    rfl
  · simp [diagonalRow,Matrix.diagonal_apply,he,Ne.symm he]

theorem diagonal_adjoint (y : V → ℝ) :
    matrixAdjoint (diagonalRow (V := V)) y = Matrix.diagonal y := by
  classical
  ext i j
  unfold matrixAdjoint
  rw [Matrix.sum_apply]
  by_cases he : i=j
  · subst j
    simp [diagonalRow,Matrix.diagonal_apply,Pi.single_apply]
  · simp [diagonalRow,Matrix.diagonal_apply,he]

def elliptope (V : Type*) [DecidableEq V] : Set (symmetricSpace V) :=
  {X | (X : Matrix V V ℝ).PosSemidef ∧ ∀ i, (X : Matrix V V ℝ) i i = 1}

/-- Compactness of the elliptope follows by scaling to trace one. -/
theorem elliptope_isCompact : IsCompact (elliptope V) := by
  classical
  have hclosed : IsClosed (elliptope V) := by
    have heq : elliptope V = {X : symmetricSpace V | (X : Matrix V V ℝ).PosSemidef} ∩
        ⋂ i : V, {X : symmetricSpace V | (X : Matrix V V ℝ) i i = 1} := by
      ext X
      simp [elliptope]
    rw [heq]
    exact (Matrix.posSemidef_is_closed.preimage continuous_subtype_val).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_subtype_val.matrix_elem i i)
        continuous_const)
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  apply (isCompact_closedBall (0 : symmetricSpace V) n).of_isClosed_subset hclosed
  intro X hX
  obtain ⟨hp,hd⟩ := hX
  change (X : Matrix V V ℝ).PosSemidef at hp
  have htr : (X : Matrix V V ℝ).trace = n := by
    simp [Matrix.trace,hd,n]
  let R : Matrix V V ℝ := n⁻¹ • (X : Matrix V V ℝ)
  have hR : R.PosSemidef := hp.smul (inv_nonneg.mpr hn.le)
  have ht : R.trace = 1 := by
    rw [show R = n⁻¹ • (X : Matrix V V ℝ) from rfl,Matrix.trace_smul,smul_eq_mul,
      htr,inv_mul_cancel₀ hn.ne']
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖(X : Matrix V V ℝ)‖ ≤ n
  apply (Matrix.norm_le_iff hn.le).mpr
  intro i j
  rw [Real.norm_eq_abs]
  have h := entry_mem_Icc hR ht i j
  have hab : |R i j| ≤ 1 := abs_le.mpr h
  change |n⁻¹ * (X : Matrix V V ℝ) i j| ≤ 1 at hab
  rw [abs_mul,abs_of_pos (inv_pos.mpr hn)] at hab
  have hh := mul_le_mul_of_nonneg_left hab hn.le
  have he : n * (n⁻¹ * |(X : Matrix V V ℝ) i j|) = |(X : Matrix V V ℝ) i j| := by
    rw [← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  rw [he,mul_one] at hh
  exact hh

/-- Attained diagonal duality, for every symmetric objective on unit Gram
matrices. This is an instantiation, not a separate separation proof. -/
theorem elliptope_attained_dual (C : Matrix V V ℝ) (hC : C.IsHermitian) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = 1) ∧
      ∃ y : V → ℝ, (Matrix.diagonal y - C).PosSemidef ∧
        (∑ i, y i) = pairing C X ∧
        ∀ Z : Matrix V V ℝ, Z.PosSemidef → (∀ i, Z i i = 1) →
          pairing C Z ≤ pairing C X := by
  classical
  let X0 : symmetricSpace V :=
    ⟨1,(mem_symmetricSpace_iff _).mpr Matrix.isHermitian_one⟩
  have hb : matrixEqualities (diagonalRow (V := V)) X0 = (fun _ : V => (1:ℝ)) := by
    funext i
    change pairing (diagonalRow i) (1 : Matrix V V ℝ) = 1
    simp [diagonalRow_pairing]
  have hset : {X : symmetricSpace V | X ∈ symmetricPSD V ∧
      matrixEqualities (diagonalRow (V := V)) X = (fun _ : V => (1:ℝ))} = elliptope V := by
    ext X
    change ((X : Matrix V V ℝ).PosSemidef ∧
        matrixEqualities (diagonalRow (V := V)) X = (fun _ : V => (1:ℝ))) ↔
      ((X : Matrix V V ℝ).PosSemidef ∧ ∀ i, (X : Matrix V V ℝ) i i = 1)
    apply and_congr_right
    intro _
    rw [funext_iff]
    exact forall_congr' fun i => by
      change (pairing (diagonalRow i) (X : Matrix V V ℝ) = 1) ↔ _
      rw [diagonalRow_pairing]
  obtain ⟨X,hX,hAX,y,hy,he⟩ :=
    attained_matrix_slater C hC (diagonalRow (V := V)) diagonalRow_hermitian
      (fun _ : V => (1:ℝ)) X0 Matrix.PosDef.one hb
      (by rw [hset]; exact elliptope_isCompact)
  have hd (i : V) : (X : Matrix V V ℝ) i i = 1 := by
    have hi := congrFun hAX i
    change pairing (diagonalRow i) (X : Matrix V V ℝ) = 1 at hi
    rwa [diagonalRow_pairing] at hi
  rw [diagonal_adjoint] at hy
  simp only [mul_one] at he
  refine ⟨X,hX,hd,y,hy,he,?_⟩
  intro Z hZ hdiag
  have hn : 0 ≤ pairing (Matrix.diagonal y - C) Z :=
    objective_nonneg (hy.hadamard hZ)
  rw [pairing_sub_left,diagonal_pairing] at hn
  simp only [hdiag,mul_one] at hn
  linarith

/-- For symmetric weights W, the Max-Cut relaxation has objective L(W)/4.
On sign vectors, the ordered-pair convention counts each cut edge once. -/
def maxCutObjective (W : Matrix V V ℝ) : Matrix V V ℝ :=
  (1/4 : ℝ) • (Matrix.diagonal (fun i => ∑ j, W i j) - W)

theorem maxCutObjective_hermitian (W : Matrix V V ℝ) (hW : W.IsHermitian) :
    (maxCutObjective W).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  have h : W j i = W i j := by simpa using hW.apply i j
  by_cases hij : i=j
  · subst j
    rfl
  · simp [maxCutObjective,Matrix.diagonal_apply,hij,Ne.symm hij,h]

/-- Goemans--Williamson SDP: a primal optimizer and a diagonal PSD
certificate attain the same value, by general Slater duality. -/
theorem maxCut_sdp_attained (W : Matrix V V ℝ) (hW : W.IsHermitian) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = 1) ∧
      ∃ y : V → ℝ, (Matrix.diagonal y - maxCutObjective W).PosSemidef ∧
        (∑ i, y i) = pairing (maxCutObjective W) X ∧
        ∀ Z : Matrix V V ℝ, Z.PosSemidef → (∀ i, Z i i = 1) →
          pairing (maxCutObjective W) Z ≤ pairing (maxCutObjective W) X :=
  elliptope_attained_dual _ (maxCutObjective_hermitian W hW)

end ThetaSDP
