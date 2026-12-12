import GraphPSDDecomposition

/-!
# Canonical block PSD extraction

The recursive leaf pieces are grouped into the canonical nontrivial blocks
and a nonnegative diagonal remainder. Unique edge ownership is used only
after the graph-theoretic block extraction has been proved.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphBlockExtraction

open FiniteBlockDecomposition GraphPSDDecomposition GraphNormalization

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem small_supported_matrix_offdiag (A : Matrix V V ℝ) (hA : A.PosSemidef)
    (T : Finset V) (hT : T.card ≤ 1) (hs : RowSupported A T)
    {u v : V} (huv : u ≠ v) : A u v = 0 := by
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · exact (huv ((Finset.card_le_one.mp hT) u hu v hv)).elim
    · exact column_eq_zero_of_diag_eq_zero A hA (hs v hv v) u
  · exact hs u hu v

/-- Every finite graph-supported PSD matrix splits into PSD matrices on the
canonical blocks and a PSD diagonal remainder, with no supplied decomposition. -/
theorem exists_block_psd_decomposition (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (hG : GraphSupported G M) :
    ∃ D : Matrix V V ℝ, ∃ P : Finset V → Matrix V V ℝ,
      D.PosSemidef ∧ (∀ u v, u ≠ v → D u v = 0) ∧
      (∀ B, (P B).PosSemidef) ∧
      (∀ B, RowSupported (P B) B) ∧
      (∀ B, GraphSupported G (P B)) ∧
      M = D + ∑ B ∈ blocks G Finset.univ, P B := by
  classical
  obtain ⟨tree, P, hP, hPS, hPG, hPL, hsum⟩ :=
    exists_irreducible_psd_decomposition G M hM hG
  let Bs := blocks G (Finset.univ : Finset V)
  let D : Matrix V V ℝ := ∑ T ∈ Finset.univ \ Bs, P T
  refine ⟨D, P, ?_, ?_, hP, hPS, hPG, ?_⟩
  · exact Matrix.posSemidef_sum _ (fun T _ => hP T)
  · intro u v huv
    change (∑ T ∈ Finset.univ \ Bs, P T) u v = 0
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro T hT
    by_cases hp : P T = 0
    · simp [hp]
    · have hsmall : T.card ≤ 1 := by
        by_contra hsmall
        have hcard : 2 ≤ T.card := by omega
        have hb : T ∈ Bs := mem_blocks_iff.mpr (tree.leaf_isBlock (hPL T hp) hcard)
        exact (Finset.mem_sdiff.mp hT).2 hb
      exact small_supported_matrix_offdiag (P T) (hP T) T hsmall (hPS T) huv
  · have hs : D + ∑ B ∈ Bs, P B = ∑ T, P T :=
      Finset.sum_sdiff (Finset.subset_univ Bs)
    exact hsum.trans hs.symm

theorem block_entry_unique (G : SimpleGraph V) (M D : Matrix V V ℝ)
    (P : Finset V → Matrix V V ℝ)
    (hD : ∀ u v, u ≠ v → D u v = 0)
    (hP : ∀ B, (P B).PosSemidef) (hPS : ∀ B, RowSupported (P B) B)
    (hsum : M = D + ∑ B ∈ blocks G Finset.univ, P B)
    {B : Finset V} (hB : B ∈ blocks G Finset.univ)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    M u v = P B u v := by
  classical
  have hother : ∀ C ∈ blocks G Finset.univ, C ≠ B → P C u v = 0 := by
    intro C hC hCB
    by_cases huC : u ∈ C
    · by_cases hvC : v ∈ C
      · have hs := blocks_inter_small hB hC (Ne.symm hCB)
        have he := (Finset.card_le_one.mp hs) u (Finset.mem_inter.mpr ⟨hu, huC⟩)
          v (Finset.mem_inter.mpr ⟨hv, hvC⟩)
        exact (huv he).elim
      · exact column_eq_zero_of_diag_eq_zero (P C) (hP C) (hPS C v hvC v) u
    · exact hPS C u huC v
  calc
    M u v = D u v + (∑ C ∈ blocks G Finset.univ, P C) u v :=
      congrArg (fun T : Matrix V V ℝ => T u v) hsum
    _ = ∑ C ∈ blocks G Finset.univ, P C u v := by
      rw [hD u v huv, zero_add, Matrix.sum_apply]
    _ = P B u v := Finset.sum_eq_single B hother (fun h => (h hB).elim)

theorem diagonal_budget (G : SimpleGraph V) (M D : Matrix V V ℝ)
    (P : Finset V → Matrix V V ℝ) (hD : D.PosSemidef)
    (hdiag : ∀ v, M v v = 1)
    (hsum : M = D + ∑ B ∈ blocks G Finset.univ, P B) (v : V) :
    (∑ B ∈ blocks G Finset.univ, P B v v) ≤ 1 := by
  have hs := congrArg (fun T : Matrix V V ℝ => T v v) hsum
  simp only [Matrix.add_apply, Matrix.sum_apply, hdiag v] at hs
  have hd : 0 ≤ D v v := hD.diag_nonneg
  linarith

/-- The full PSD block adapter, including heterogeneous powers and all
zero-diagonal boundary cases. Local correlations are identity-extended to V;
restriction to the block vertices gives the usual local correlation matrix. -/
theorem exists_block_adapter (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : GraphAllocation.SupportedCorrelation G M) :
    ∃ D : Matrix V V ℝ, ∃ P R : Finset V → Matrix V V ℝ,
      D.PosSemidef ∧ (∀ u v, u ≠ v → D u v = 0) ∧
      (∀ B, (P B).PosSemidef) ∧
      (∀ B, RowSupported (P B) B) ∧
      M = D + ∑ B ∈ blocks G Finset.univ, P B ∧
      (∀ B, GraphAllocation.SupportedCorrelation G (R B)) ∧
      (∀ B u v, u ≠ v → (u ∉ B ∨ v ∉ B) → R B u v = 0) ∧
      (∀ v, (∑ B ∈ blocks G Finset.univ, P B v v) ≤ 1) ∧
      (∀ B ∈ blocks G Finset.univ, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        M u v = Real.sqrt (P B u u) * Real.sqrt (P B v v) * R B u v) ∧
      (∀ r : Finset V → ℝ, (∀ B ∈ blocks G Finset.univ, 2 ≤ r B) →
        (∀ v, (∑ B ∈ blocks G Finset.univ, (P B v v) ^ (r B / 2)) ≤ 1) ∧
        (∀ B ∈ blocks G Finset.univ, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
          |M u v| ^ (r B) = (P B u u) ^ (r B / 2) *
            (P B v v) ^ (r B / 2) * |R B u v| ^ (r B))) := by
  classical
  obtain ⟨D, P, hD, hDoff, hP, hPS, hPG, hsum⟩ :=
    exists_block_psd_decomposition G M hM.1 hM.2.2
  let R : Finset V → Matrix V V ℝ := fun B => normalizedMatrix (P B)
  have hbudget := diagonal_budget G M D P hD hM.2.1 hsum
  have hentry {B : Finset V} (hB : B ∈ blocks G Finset.univ)
      {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) : M u v = P B u v :=
    block_entry_unique G M D P hDoff hP hPS hsum hB hu hv huv
  refine ⟨D, P, R, hD, hDoff, hP, hPS, hsum, ?_, ?_, hbudget, ?_, ?_⟩
  · intro B
    exact normalizedMatrix_supported G (P B) (hP B) (hPG B)
  · intro B u v huv hout
    have hz : P B u v = 0 := by
      rcases hout with hu | hv
      · exact hPS B u hu v
      · exact column_eq_zero_of_diag_eq_zero (P B) (hP B) (hPS B v hv v) u
    simp [R, normalizedMatrix_entry _ huv, hz]
  · intro B hB u hu v hv huv
    rw [hentry hB hu hv huv]
    exact normalizedMatrix_factorization (P B) (hP B) u v
  · intro r hr
    constructor
    · intro v
      calc
        (∑ B ∈ blocks G Finset.univ, (P B v v) ^ (r B / 2)) ≤
            ∑ B ∈ blocks G Finset.univ, P B v v := by
          apply Finset.sum_le_sum
          intro B hB
          have hp : 0 ≤ P B v v := (hP B).diag_nonneg
          have hb : P B v v ≤ 1 := le_trans
            (Finset.single_le_sum (fun C _ => (hP C).diag_nonneg) hB) (hbudget v)
          exact Real.rpow_le_self_of_le_one hp hb (by linarith [hr B hB])
        _ ≤ 1 := hbudget v
    · intro B hB u hu v hv huv
      rw [hentry hB hu hv huv]
      exact normalizedMatrix_rpow_factorization (P B) (hP B) (r B) u v

end

end UnifiedPSD.GraphBlockExtraction
