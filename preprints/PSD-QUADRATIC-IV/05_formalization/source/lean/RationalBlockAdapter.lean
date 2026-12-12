import RationalPSDDecomposition
import RationalNormalization
import GraphBlockGraphs

/-! # Rational block data extracted from a rational supported correlation matrix

The local realizations certify the rational squared entries. The rational
description itself consists of the PSD pieces, their diagonal budgets, and
the quotient formula for normalized squares.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalBlockAdapter

open GraphAllocation GraphNormalization GraphPSDDecomposition
  GraphBlockExtraction GraphBlockGraphs FiniteBlockDecomposition
  RationalMatrixEntries RationalNormalization

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_rational_block_psd_decomposition (G : SimpleGraph V)
    (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (hG : GraphSupported G M) (hQ : RationalEntries M) :
    ∃ D : Matrix V V ℝ, ∃ P : Finset V → Matrix V V ℝ,
      D.PosSemidef ∧ (∀ u v, u ≠ v → D u v = 0) ∧
      (∀ B, (P B).PosSemidef) ∧
      (∀ B, RowSupported (P B) B) ∧
      (∀ B, GraphSupported G (P B)) ∧
      M = D + ∑ B ∈ blocks G Finset.univ, P B ∧
      RationalEntries D ∧ (∀ B, RationalEntries (P B)) := by
  classical
  obtain ⟨tree, P, hP, hPS, hPG, hPL, hsum, hPQ⟩ :=
    RationalPSDDecomposition.exists_irreducible_rational_psd_decomposition G M hM hG hQ
  let Bs := blocks G (Finset.univ : Finset V)
  let D : Matrix V V ℝ := ∑ T ∈ Finset.univ \ Bs, P T
  refine ⟨D, P, ?_, ?_, hP, hPS, hPG, ?_, ?_, hPQ⟩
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
  · exact rationalEntries_finset_sum _ P (fun T _ => hPQ T)

structure RationalBlockData (G : SimpleGraph V) (M : Matrix V V ℝ) where
  piece : BlockIndex G → Matrix V V ℚ
  realization : BlockIndex G → Matrix V V ℝ
  supported : ∀ B, SupportedCorrelation (blockGraph G B.val) (realization B)
  diagonal_nonneg : ∀ B v, 0 ≤ piece B v v
  diagonal_budget : ∀ v, ∑ B, piece B v v ≤ 1
  row_zero : ∀ B u, u ∉ B.val → ∀ v, piece B u v = 0
  normalized_squares : ∀ B u v,
    (realization B u v) ^ 2 = (normalizedSquares (piece B) u v : ℝ)
  factorization : ∀ B u, u ∈ B.val → ∀ v, v ∈ B.val → u ≠ v →
    (M u v) ^ 2 =
      ((piece B u u * piece B v v * normalizedSquares (piece B) u v : ℚ) : ℝ)

/-- The local rational data are consequences of the arbitrary input matrix. -/
theorem exists_rational_block_data (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : SupportedCorrelation G M) (hQ : RationalEntries M) :
    Nonempty (RationalBlockData G M) := by
  classical
  obtain ⟨D, P, hD, hDoff, hP, hPS, hPG, hsum, _, hPQ⟩ :=
    exists_rational_block_psd_decomposition G M hM.1 hM.2.2 hQ
  choose Q hQ using fun B => (hPQ B).exists_matrix
  let R : BlockIndex G → Matrix V V ℝ := fun B => normalizedMatrix (P B.val)
  have hbudget := diagonal_budget G M D P hD hM.2.1 hsum
  refine ⟨{
    piece := fun B => Q B.val
    realization := R
    supported := ?_
    diagonal_nonneg := ?_
    diagonal_budget := ?_
    row_zero := ?_
    normalized_squares := ?_
    factorization := ?_ }⟩
  · intro B
    apply supported_block_of_global G B.val (R B)
    · exact normalizedMatrix_supported G (P B.val) (hP B.val) (hPG B.val)
    · intro u v huv hout
      have hz : P B.val u v = 0 := by
        rcases hout with hu | hv
        · exact hPS B.val u hu v
        · exact column_eq_zero_of_diag_eq_zero (P B.val) (hP B.val) (hPS B.val v hv v) u
      simp [R, normalizedMatrix_entry _ huv, hz]
  · intro B v
    have h : (0 : ℝ) ≤ Q B.val v v := by
      rw [← hQ B.val v v]
      exact (hP B.val).diag_nonneg
    exact_mod_cast h
  · intro v
    have h : (∑ B : BlockIndex G, (Q B.val v v : ℝ)) ≤ 1 := by
      simp_rw [← hQ]
      rw [Finset.sum_coe_sort (blocks G Finset.univ)
        (fun B : Finset V => P B v v)]
      exact hbudget v
    exact_mod_cast h
  · intro B u hu v
    have h : (Q B.val u v : ℝ) = 0 := (hQ B.val u v).symm.trans (hPS B.val u hu v)
    exact_mod_cast h
  · intro B u v
    exact normalizedMatrix_square_cast (P B.val) (hP B.val) (Q B.val) (hQ B.val) u v
  · intro B u hu v hv huv
    rw [block_entry_unique G M D P hDoff hP hPS hsum B.property hu hv huv]
    rw [normalizedMatrix_square_factorization (P B.val) (hP B.val) u v,
      normalizedMatrix_square_cast (P B.val) (hP B.val) (Q B.val) (hQ B.val) u v,
      hQ B.val u u, hQ B.val v v]
    push_cast
    rfl

def categoryMass {G : SimpleGraph V} {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (v : V) : Option (BlockIndex G) → ℚ
  | none => 1 - ∑ B, data.piece B v v
  | some B => data.piece B v v

theorem categoryMass_nonneg {G : SimpleGraph V} {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (v : V) (B : Option (BlockIndex G)) :
    0 ≤ categoryMass data v B := by
  cases B with
  | none => exact sub_nonneg.mpr (data.diagonal_budget v)
  | some B => exact data.diagonal_nonneg B v

theorem categoryMass_sum {G : SimpleGraph V} {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (v : V) : ∑ B, categoryMass data v B = 1 := by
  rw [Fintype.sum_option]
  simp [categoryMass]

end

end UnifiedPSD.RationalBlockAdapter
