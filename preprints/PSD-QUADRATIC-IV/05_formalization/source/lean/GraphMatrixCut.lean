import GraphCutAdapter

/-!
# Disjoint PSD cuts and preservation of previously absent vertices

These statements complement the one-vertex cut with the empty-separator
case, and show that recursive splitting cannot introduce mass at a vertex
whose original diagonal mass is zero.
-/

namespace UnifiedPSD.GraphMatrixCut

open GraphNormalization

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def mask (M : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => if v ∈ S then (1 : ℝ) else 0) * M *
    Matrix.diagonal (fun v => if v ∈ S then (1 : ℝ) else 0)

theorem mask_entry (M : Matrix V V ℝ) (S : Finset V) (u v : V) :
    mask M S u v = if u ∈ S ∧ v ∈ S then M u v else 0 := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [mask, Matrix.diagonal_mul, Matrix.mul_diagonal, hu, hv]

theorem mask_posSemidef (M : Matrix V V ℝ) (hM : M.PosSemidef) (S : Finset V) :
    (mask M S).PosSemidef := by
  let D : Matrix V V ℝ := Matrix.diagonal (fun v => if v ∈ S then (1 : ℝ) else 0)
  have hd : D.conjTranspose = D := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [D]
    · simp [D, Matrix.diagonal, huv, Ne.symm huv]
  have h := hM.mul_mul_conjTranspose_same D
  rw [hd] at h
  exact h

theorem mask_row_zero (M : Matrix V V ℝ) (S : Finset V) {u : V} (hu : u ∉ S)
    (v : V) : mask M S u v = 0 := by
  simp [mask_entry, hu]

theorem mask_add_complement (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (L : Finset V) (hcross : ∀ u ∈ L, ∀ v, v ∉ L → M u v = 0) :
    M = mask M L + mask M (Finset.univ \ L) := by
  ext u v
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
  · simp [mask_entry, hu, hv]
  · simp [mask_entry, hu, hv, hcross u hu v hv]
  · have hz : M u v = 0 := by
      have he := congrArg (fun T : Matrix V V ℝ => T u v) hM.isHermitian.eq
      have hr := hcross v hv u hu
      simpa [hr] using he.symm
    simp [mask_entry, hu, hv, hz]
  · simp [mask_entry, hu, hv]

theorem exists_psd_disjoint_split (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (L : Finset V) (hcross : ∀ u ∈ L, ∀ v, v ∉ L → M u v = 0) :
    ∃ A B : Matrix V V ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ M = A + B ∧
      (∀ u v, u ∉ L → A u v = 0) ∧
      (∀ u v, u ∈ L → B u v = 0) := by
  refine ⟨mask M L, mask M (Finset.univ \ L), mask_posSemidef M hM L,
    mask_posSemidef M hM _, mask_add_complement M hM L hcross, ?_, ?_⟩
  · intro u v hu
    exact mask_row_zero M L hu v
  · intro u v hu
    simp [mask_entry, hu]

omit [Fintype V] [DecidableEq V] in
/-- Nonnegative PSD diagonal masses prevent cancellation at absent vertices. -/
theorem split_zero_diagonal (M A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : M = A + B)
    {u : V} (hu : M u u = 0) : A u u = 0 ∧ B u u = 0 := by
  have hs := congrArg (fun T : Matrix V V ℝ => T u u) hsum
  change M u u = A u u + B u u at hs
  have ha : 0 ≤ A u u := hA.diag_nonneg
  have hb : 0 ≤ B u u := hB.diag_nonneg
  constructor <;> linarith

theorem split_zero_rows (M A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : M = A + B)
    {u : V} (hu : M u u = 0) (v : V) : A u v = 0 ∧ B u v = 0 := by
  have hz := split_zero_diagonal M A B hA hB hsum hu
  exact ⟨row_eq_zero_of_diag_eq_zero A hA hz.1 v,
    row_eq_zero_of_diag_eq_zero B hB hz.2 v⟩

end

end UnifiedPSD.GraphMatrixCut
