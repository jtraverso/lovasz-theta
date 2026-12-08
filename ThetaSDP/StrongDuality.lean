module

public import ThetaSDP.EdgeHypograph
public import ThetaSDP.WeakDuality

/-! Attained strong duality for the real trace-one Lovász SDP.
A supporting functional of the edge hypograph produces the dual matrix. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

/-- Coordinate expansion of a linear functional on a real finite matrix space. -/
theorem functional_matrix_eval [DecidableEq V]
    (f : StrongDual ℝ ((V → V → ℝ) × ℝ)) (u : V → V → ℝ) :
    f (u,0) = ∑ i : V, ∑ j : V, f (Pi.single i (Pi.single j (1:ℝ)),0) * u i j := by
  classical
  let ell : (V → V → ℝ) →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.inl ℝ (V → V → ℝ) ℝ)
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
  change ell u = _
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change u i j * f (Pi.single i (Pi.single j (1:ℝ)),0) =
    f (Pi.single i (Pi.single j (1:ℝ)),0) * u i j
  ring

theorem trace_vecMulVec (v : V → ℝ) :
    (Matrix.vecMulVec v v).trace = ∑ i, v i ^ 2 := by
  simp [Matrix.trace, Matrix.vecMulVec, pow_two]

/-- Positivity on the trace-one PSD slice characterizes PSD for Hermitian matrices. -/
theorem psd_of_nonneg_on_trace_one {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → 0 ≤ pairing A X) :
    A.PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, ?_⟩
  intro v
  rw [star_trivial, ← pairing_vecMulVec]
  let R := Matrix.vecMulVec v v
  let q : ℝ := ∑ i : V, v i ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  by_cases hq0 : q = 0
  · have hv (i : V) : v i = 0 := by
      have hh := Finset.single_le_sum
        (f := fun i : V => v i ^ 2) (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i)
      change v i ^ 2 ≤ q at hh
      rw [hq0] at hh
      nlinarith
    simp [pairing, Matrix.vecMulVec, hv]
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hR : R.PosSemidef := by
      simpa [R] using Matrix.posSemidef_vecMulVec_self_star v
    have htr : (q⁻¹ • R).trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, trace_vecMulVec]
      exact inv_mul_cancel₀ hq0
    have hpos := h (q⁻¹ • R) (hR.smul (inv_nonneg.mpr hq)) htr
    rw [pairing_smul_right] at hpos
    by_contra! hneg
    exact (not_lt_of_ge hpos) (mul_neg_of_pos_of_neg (inv_pos.mpr hqp) hneg)

/-- Attained duality: there is an edge-supported correction at the exact
primal optimum. The proof has no external LovaszTheta dependency. -/
theorem exists_dual_certificate [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (theta G • (1 : Matrix V V ℝ) - allOnes + Y).PosSemidef := by
  classical
  obtain ⟨f,hβ,hf⟩ := exists_edge_support G
  let β := f (0,1)
  let C : Matrix V V ℝ := fun i j =>
    if G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ)),0) else 0
  let Y : Matrix V V ℝ := (-1/(2*β)) • (C + Cᵀ)
  have hYzero (i j : V) (he : ¬ G.Adj i j) : Y i j = 0 := by
    have he' : ¬ G.Adj j i := fun h => he h.symm
    change (-1/(2*β)) * (C i j + C j i) = 0
    have hci : C i j = 0 := if_neg he
    have hcj : C j i = 0 := if_neg he'
    rw [hci,hcj,add_zero,mul_zero]
  refine ⟨Y,hYzero,?_⟩
  let A : Matrix V V ℝ := theta G • (1 : Matrix V V ℝ) - allOnes + Y
  have hAH : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change theta G * (1 : Matrix V V ℝ) j i - 1 + (-1/(2*β)) * (C j i + C i j) =
      theta G * (1 : Matrix V V ℝ) i j - 1 + (-1/(2*β)) * (C i j + C j i)
    rw [add_comm (C j i) (C i j)]
    by_cases he : i = j
    · subst j
      rfl
    · simp [Matrix.one_apply, he, Ne.symm he]
  apply psd_of_nonneg_on_trace_one hAH
  intro X hX htr
  let u : V → V → ℝ := fun i j => if G.Adj i j then X i j else 0
  have hu : (u,objective X) ∈ hypograph G := by
    refine ⟨X,hX,htr,?_,le_rfl⟩
    intro i j he
    have hsym : X j i = X i j := by simpa using hX.isHermitian.apply i j
    simp only [u,he,he.symm,if_true,hsym]
    ring
  have hlin := hf (u,objective X) hu
  rw [functional_split f u (objective X), functional_split f 0 (theta G)] at hlin
  have hzero : f (0, (0:ℝ)) = 0 := by
    change f 0 = 0
    exact map_zero f
  rw [hzero,zero_add,functional_matrix_eval f u] at hlin
  have heval : (∑ i : V, ∑ j : V, f (Pi.single i (Pi.single j (1:ℝ)),0) * u i j) =
      pairing C X := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : G.Adj i j <;> simp [C,u,he]
  rw [heval] at hlin
  change pairing C X + objective X * β ≤ theta G * β at hlin
  have hβ' : 0 < β := hβ
  have hineq : pairing C X / β + objective X ≤ theta G := by
    have hnorm : pairing C X / β * β = pairing C X := div_mul_cancel₀ _ hβ'.ne'
    apply le_of_mul_le_mul_right _ hβ'
    rw [add_mul, hnorm]
    exact hlin
  have hy : pairing Y X = -(pairing C X / β) := by
    rw [show Y = (-1/(2*β)) • (C + Cᵀ) from rfl,
      pairing_smul_left,pairing_add_left,pairing_transpose_left C X hX.isHermitian]
    field_simp
    <;> ring
  rw [show A = theta G • (1 : Matrix V V ℝ) - allOnes + Y from rfl,
    pairing_add_left,pairing_sub_left,pairing_smul_left,pairing_one_left,
    htr,mul_one,pairing_allOnes_left,hy]
  linarith

end ThetaSDP
