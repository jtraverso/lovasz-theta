module

public import ThetaSDP.StrongDuality

/-! Exact robust PSD test for a symmetric nonnegative entrywise envelope.
The comparison uses absolute vectors and is independent of eigensolvers. -/

@[expose] public section

noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The lower envelope is the worst case for PSD of a diagonally centered
symmetric interval matrix. This equivalence includes equality at the radius. -/
theorem pairing_diagonal_left (d : V → ℝ) (X : Matrix V V ℝ) :
    pairing (Matrix.diagonal d) X = ∑ i, d i * X i i := by
  classical
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply]

theorem robust_diagonal_center_psd_iff (d : V → ℝ) (W : Matrix V V ℝ)
    (hW : W.IsHermitian) (hn : ∀ i j, 0 ≤ W i j) :
    (∀ Z : Matrix V V ℝ, Z.IsHermitian → (∀ i j, |Z i j| ≤ W i j) →
      (Matrix.diagonal d + Z).PosSemidef) ↔
    (Matrix.diagonal d - W).PosSemidef := by
  classical
  constructor
  · intro h
    have hneg : (-W).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      have he : W j i = W i j := by simpa using hW.apply i j
      simp [he]
    have hbound (i j : V) : |(-W) i j| ≤ W i j := by
      change |-W i j| ≤ W i j
      rw [abs_neg, abs_of_nonneg (hn i j)]
    simpa [sub_eq_add_neg] using h (-W) hneg hbound
  · intro h Z hZ hbound
    have hHerm : (Matrix.diagonal d + Z).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      have he : Z j i = Z i j := by simpa using hZ.apply i j
      by_cases hij : i=j
      · subst j
        rfl
      · simp [Matrix.diagonal_apply,hij,Ne.symm hij,he]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, ?_⟩
    intro v
    let a : V → ℝ := fun i => |v i|
    have hq := h.dotProduct_mulVec_nonneg a
    rw [star_trivial, ← pairing_vecMulVec, pairing_sub_left] at hq
    have hdiag : pairing (Matrix.diagonal d) (Matrix.vecMulVec a a) =
        pairing (Matrix.diagonal d) (Matrix.vecMulVec v v) := by
      rw [pairing_diagonal_left, pairing_diagonal_left]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.vecMulVec, Matrix.of_apply]
      have ha : a i*a i = v i*v i := by
        simpa [a,pow_two] using sq_abs (v i)
      rw [ha]
    rw [hdiag] at hq
    have hterm (i j : V) : -(W i j * (a i * a j)) ≤ Z i j * (v i * v j) := by
      have hh := mul_le_mul_of_nonneg_right (hbound i j) (abs_nonneg (v i * v j))
      rw [abs_mul] at hh
      have hl := neg_abs_le (Z i j * (v i * v j))
      rw [abs_mul, abs_mul] at hl
      dsimp [a]
      linarith only [hh, hl]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V))
        (fun j _ => hterm i j))
    have hsum' : -pairing W (Matrix.vecMulVec a a) ≤ pairing Z (Matrix.vecMulVec v v) := by
      simpa [pairing, Matrix.vecMulVec, Finset.sum_neg_distrib] using hsum
    rw [star_trivial, ← pairing_vecMulVec, pairing_add_left]
    linarith only [hq, hsum']

/-- Scalar specialization of the general diagonal-center criterion. -/
theorem robust_diagonal_psd_iff (c : ℝ) (W : Matrix V V ℝ)
    (hW : W.IsHermitian) (hn : ∀ i j, 0 ≤ W i j) :
    (∀ Z : Matrix V V ℝ, Z.IsHermitian → (∀ i j, |Z i j| ≤ W i j) →
      (c • (1 : Matrix V V ℝ) + Z).PosSemidef) ↔
    (c • (1 : Matrix V V ℝ) - W).PosSemidef := by
  have hd : Matrix.diagonal (fun _ : V => c) = c • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  simpa only [hd] using robust_diagonal_center_psd_iff (fun _ : V => c) W hW hn

/-- Nonnegative graph-supported envelope, including the zero diagonal. -/
def adjacencyEnvelope (G : SimpleGraph V) (δ : ℝ) : Matrix V V ℝ := by
  classical
  exact fun i j => if G.Adj i j then δ else 0

/-- Exact feasibility of the symmetric edge-coordinate box is determined by
a single matrix, not by the exponentially many sign choices. -/
theorem edge_box_psd_iff (G : SimpleGraph V) (c δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
      (c • (1 : Matrix V V ℝ) + edgePart G u).PosSemidef) ↔
    (c • (1 : Matrix V V ℝ) - adjacencyEnvelope G δ).PosSemidef := by
  classical
  let W := adjacencyEnvelope G δ
  have hW : W.IsHermitian := by
    have he : W = edgePart G (fun _ _ => δ) := by
      ext i j
      by_cases hij : G.Adj i j <;> simp [W, adjacencyEnvelope, edgePart, hij] <;> ring
    rw [he]
    exact edgePart_hermitian G _
  have hWn (i j : V) : 0 ≤ W i j := by
    by_cases hij : G.Adj i j <;> simp [W, adjacencyEnvelope, hij, hδ]
  constructor
  · intro h
    have hw := h (fun _ _ => -δ) (by intro i j; rw [abs_neg, abs_of_nonneg hδ])
    have he : edgePart G (fun _ _ => -δ) = -W := by
      ext i j
      by_cases hij : G.Adj i j <;> simp [W, adjacencyEnvelope, edgePart, hij] <;> ring
    rw [he] at hw
    simpa [W, sub_eq_add_neg] using hw
  · intro h u hu
    apply (robust_diagonal_psd_iff c W hW hWn).mpr h _ (edgePart_hermitian G u)
    intro i j
    by_cases he : G.Adj i j
    · have ha := hu i j
      have hb := hu j i
      simp only [W, adjacencyEnvelope, edgePart, he, if_true, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hab := abs_add_le (u i j) (u j i)
      linarith
    · simp [W, adjacencyEnvelope, edgePart, he]

end ThetaSDP
