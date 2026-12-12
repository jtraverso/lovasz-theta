import RationalGramProjection
import RationalMatrixEntries
import GraphCutAdapter

/-! # Rational PSD splitting at an actual graph cut

The input matrix has rational entries and may be singular. Its Gram vectors
need not be rational. The projection mass is proved rational by its normal
equations; all remaining entries are preserved input entries or zero.
-/

namespace UnifiedPSD.RationalMatrixCut

open GraphGramCut GraphCutAdapter GramSplit RationalGramProjection
  RationalMatrixEntries

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_rational_psd_cut_split (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (hQ : RationalEntries M)
    (c : V) (L : Finset V) (hc : c ∉ L)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → M u v = 0) :
    ∃ A B : Matrix V V ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ M = A + B ∧
      (∀ u v, u ≠ c → u ∉ L → A u v = 0) ∧
      (∀ u v, u ∈ L → B u v = 0) ∧
      RationalEntries A ∧ RationalEntries B := by
  obtain ⟨U, hU⟩ := exists_gram_realization M hM
  obtain ⟨Q, hMQ⟩ := hQ.exists_matrix
  let UL : {v : V // v ∈ L} → EuclideanSpace ℝ V := fun v => U v
  let p := cutProjection UL (U c)
  let q := cutRemainder UL (U c)
  have hcrossU : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → inner ℝ (U u) (U v) = 0 := by
    intro u hu v hvc hvL
    simpa [hU] using hcross u hu v hvc hvL
  obtain ⟨v, _, _, hmass⟩ := exists_rational_projection UL (U c)
    (fun i j => Q j.val i.val) (fun i => Q c i.val)
    (by intro i j; simpa [UL, hU] using hMQ j.val i.val)
    (by intro i; simpa [UL, hU] using hMQ c i.val)
  let U₁ := cutLeft U c L p
  let U₂ := cutRight U c L q
  have hpq : p + q = U c := cutProjection_add_cutRemainder UL (U c)
  have horth : ∀ u v, inner ℝ (U₁ u) (U₂ v) = 0 := by
    apply cutLeft_right_inner_zero U c L p q
      (cutProjection_orthogonal_cutRemainder UL (U c))
    · intro u hu
      exact cutRemainder_orthogonal_left UL (U c) ⟨u, hu⟩
    · intro w hwc hwL
      exact inner_eq_zero_of_mem_familySpan UL (U w)
        (fun u => hcrossU u u.property w hwc hwL) (cutProjection_mem_span UL (U c))
    · exact hcrossU
  let A := Matrix.gram ℝ U₁
  let B := Matrix.gram ℝ U₂
  have hA : A.PosSemidef := Matrix.posSemidef_gram ℝ U₁
  have hB : B.PosSemidef := Matrix.posSemidef_gram ℝ U₂
  have hsum : M = A + B := by
    change M = Matrix.gram ℝ U₁ + Matrix.gram ℝ U₂
    rw [hU, ← gram_add_of_cross_zero U₁ U₂ horth]
    congr 1
    funext w
    exact (cutLeft_add_cutRight U c L p q hpq w).symm
  have hleft : ∀ u w, u ≠ c → u ∉ L → A u w = 0 := by
    intro u w huc huL
    simp [A, U₁, cutLeft, huc, huL]
  have hright : ∀ u w, u ∈ L → B u w = 0 := by
    intro u w huL
    have huc : u ≠ c := fun h => hc (h ▸ huL)
    simp [B, U₂, cutRight, huc, huL]
  have hAQ : RationalEntries A := by
    intro u w
    by_cases huw : u = w
    · subst w
      by_cases huc : u = c
      · subst u
        refine ⟨∑ i, Q c i.val * v i, ?_⟩
        simpa [A, U₁, cutLeft, p, real_inner_self_eq_norm_sq] using hmass
      · by_cases huL : u ∈ L
        · obtain ⟨z, hz⟩ := hQ u u
          exact ⟨z, by simpa [A, U₁, cutLeft, huc, huL, hU] using hz⟩
        · exact ⟨0, by simp [A, U₁, cutLeft, huc, huL]⟩
    · rw [left_piece_entry M A B hA hB hsum c L hleft hright huw]
      split
      · exact hQ u w
      · exact ⟨0, by simp⟩
  have hBQ : RationalEntries B := by
    have heq : B = M - A := by rw [hsum]; abel
    rw [heq]
    exact hQ.sub hAQ
  exact ⟨A, B, hA, hB, hsum, hleft, hright, hAQ, hBQ⟩

end

end UnifiedPSD.RationalMatrixCut
