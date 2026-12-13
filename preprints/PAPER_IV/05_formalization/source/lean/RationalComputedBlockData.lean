import RationalScheduledDecomposition
import RationalBlockAdapter

/-! # Computed block pieces supply the rational compact-law interface

The numerical `piece` field of the existing `RationalBlockData` is exactly
the output of `runGraph`. Its real normalized correlations certify the
squared rational coordinates and do not occur in the numerical program.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedBlockData

open RationalScheduledDecomposition RationalEffectiveCut RationalBlockAdapter
  RationalNormalization GraphAllocation GraphNormalization GraphPSDDecomposition
  GraphBlockExtraction GraphBlockGraphs FiniteBlockDecomposition

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The computed rational PSD pieces provide every numerical field of the
block adapter used by the compact-law construction. The theorem starts
with the actual rational supported input and supplies its realizability. -/
theorem computed_block_data (Q : Matrix V V ℚ)
    (hM : SupportedCorrelation G (realMatrix Q)) :
    ∃ out : Output V, runGraph G Q = some out ∧
      ∃ data : RationalBlockData G (realMatrix Q),
        ∀ B, data.piece B = out.piece B.val := by
  classical
  obtain ⟨out, hout, cert⟩ := runGraph_correct G Q hM.1 hM.2.2
  let D : Matrix V V ℝ := realMatrix out.diagonal
  let P : Finset V → Matrix V V ℝ := fun B => realMatrix (out.piece B)
  let R : BlockIndex G → Matrix V V ℝ := fun B => normalizedMatrix (P B.val)
  have hsum : realMatrix Q = D + ∑ B ∈ blocks G Finset.univ, P B := by
    ext u v
    have hs := congrArg (fun T : Matrix V V ℚ => T u v) cert.sum
    simp only [Matrix.add_apply, Matrix.sum_apply] at hs
    simp only [Matrix.add_apply, Matrix.sum_apply, D, P, realMatrix]
    exact_mod_cast hs
  have hD : D.PosSemidef := cert.diagonal_psd
  have hDoff : ∀ u v, u ≠ v → D u v = 0 := by
    intro u v huv
    simp [D, realMatrix, cert.diagonal_zero u v huv]
  have hP : ∀ B, (P B).PosSemidef := cert.piece_psd
  have hPS : ∀ B, RowSupported (P B) B := by
    intro B u hu v
    simp [P, realMatrix, cert.piece_rows B u hu v]
  have hPG : ∀ B, GraphSupported G (P B) := cert.piece_graph
  have hbudget := diagonal_budget G (realMatrix Q) D P hD hM.2.1 hsum
  let data : RationalBlockData G (realMatrix Q) := {
    piece := fun B => out.piece B.val
    realization := R
    supported := by
      intro B
      apply supported_block_of_global G B.val (R B)
      · exact normalizedMatrix_supported G (P B.val) (hP B.val) (hPG B.val)
      · intro u v huv houtside
        have hz : P B.val u v = 0 := by
          rcases houtside with hu | hv
          · exact hPS B.val u hu v
          · exact column_eq_zero_of_diag_eq_zero (P B.val) (hP B.val)
              (hPS B.val v hv v) u
        simp [R, normalizedMatrix_entry _ huv, hz]
    diagonal_nonneg := by
      intro B v
      have h : (0 : ℝ) ≤ (out.piece B.val v v : ℝ) := (hP B.val).diag_nonneg
      exact_mod_cast h
    diagonal_budget := by
      intro v
      have h : (∑ B : BlockIndex G, (out.piece B.val v v : ℝ)) ≤ 1 := by
        change (∑ B : BlockIndex G, P B.val v v) ≤ 1
        rw [Finset.sum_coe_sort (blocks G Finset.univ)
          (fun B : Finset V => P B v v)]
        exact hbudget v
      exact_mod_cast h
    row_zero := by
      intro B u hu v
      exact cert.piece_rows B.val u hu v
    normalized_squares := by
      intro B u v
      exact normalizedMatrix_square_cast (P B.val) (hP B.val) (out.piece B.val)
        (fun _ _ => rfl) u v
    factorization := by
      intro B u hu v hv huv
      rw [block_entry_unique G (realMatrix Q) D P hDoff hP hPS hsum B.property hu hv huv]
      rw [normalizedMatrix_square_factorization (P B.val) (hP B.val) u v,
        normalizedMatrix_square_cast (P B.val) (hP B.val) (out.piece B.val)
          (fun _ _ => rfl) u v]
      push_cast
      rfl }
  exact ⟨out, hout, data, fun _ => rfl⟩

end UnifiedPSD.RationalComputedBlockData
