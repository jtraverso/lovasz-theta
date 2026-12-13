import RationalPivotDescent
import GraphCutAdapter

/-! # An effective rational split at a graph vertex cut

The numerical program takes only a rational matrix, a cut vertex, and the
finite left side. It solves the rational normal equations and constructs
both output matrices by entry formulas. Real Gram vectors occur only in
the correctness proof. Singular and empty normal equations are allowed.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalEffectiveCut

open RationalPivotDescent GraphGramCut GraphCutAdapter GramSplit

variable {V : Type*} [Fintype V] [LinearOrder V]

def leftMatrix (Q : Matrix V V ℚ) (c : V) (L : Finset V) (a : ℚ) :
    Matrix V V ℚ := fun u v =>
  if u = c ∧ v = c then a
  else if (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L) then Q u v else 0

def cutMass (Q : Matrix V V ℚ) (c : V) (L : Finset V) : Option ℚ :=
  projectionMass (fun i j : {v : V // v ∈ L} => Q j.val i.val)
    (fun i => Q c i.val)

def split (Q : Matrix V V ℚ) (c : V) (L : Finset V) :
    Option (Matrix V V ℚ × Matrix V V ℚ) :=
  (cutMass Q c L).map (fun a => (leftMatrix Q c L a, Q - leftMatrix Q c L a))

noncomputable def realMatrix (Q : Matrix V V ℚ) : Matrix V V ℝ :=
  fun u v => (Q u v : ℝ)

omit [Fintype V] in
theorem leftMatrix_eq_of_split (Q : Matrix V V ℚ) (A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : realMatrix Q = A + B)
    (c : V) (L : Finset V) (a : ℚ)
    (hleft : ∀ u v, u ≠ c → u ∉ L → A u v = 0)
    (hright : ∀ u v, u ∈ L → B u v = 0)
    (hmass : A c c = (a : ℝ)) :
    realMatrix (leftMatrix Q c L a) = A := by
  ext u v
  by_cases huv : u = v
  · subst v
    by_cases huc : u = c
    · subst u
      simpa [realMatrix, leftMatrix] using hmass.symm
    · by_cases huL : u ∈ L
      · have hs := congrArg (fun T : Matrix V V ℝ => T u u) hsum
        have hb := hright u u huL
        simpa [realMatrix, leftMatrix, huc, huL, hb] using hs
      · simpa [realMatrix, leftMatrix, huc, huL] using (hleft u u huc huL).symm
  · have hn : ¬ (u = c ∧ v = c) := by
      rintro ⟨hu, hv⟩
      exact huv (hu.trans hv.symm)
    have he := left_piece_entry (realMatrix Q) A B hA hB hsum c L hleft hright huv
    by_cases hboth : (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L)
    · simpa [realMatrix, leftMatrix, hn, hboth] using he.symm
    · simpa [realMatrix, leftMatrix, hn, hboth] using he.symm

/-- The returned rational matrices are PSD, sum to the input, and are
supported on the two sides of the actual cut. No solution or Gram
representation is an input to the program. -/
theorem split_correct (Q : Matrix V V ℚ) (hQ : (realMatrix Q).PosSemidef)
    (c : V) (L : Finset V) (hc : c ∉ L)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → Q u v = 0) :
    ∃ A B : Matrix V V ℚ,
      split Q c L = some (A, B) ∧
      (realMatrix A).PosSemidef ∧ (realMatrix B).PosSemidef ∧
      Q = A + B ∧
      (∀ u v, u ≠ c → u ∉ L → A u v = 0) ∧
      (∀ u v, u ∈ L → B u v = 0) := by
  obtain ⟨U, hU⟩ := exists_gram_realization (realMatrix Q) hQ
  let UL : {v : V // v ∈ L} → EuclideanSpace ℝ V := fun v => U v
  let p := cutProjection UL (U c)
  let q := cutRemainder UL (U c)
  have hcrossU : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → inner ℝ (U u) (U v) = 0 := by
    intro u hu v hvc hvL
    have he := congrArg (fun T : Matrix V V ℝ => T u v) hU
    simpa [realMatrix, hcross u hu v hvc hvL] using he.symm
  obtain ⟨a, ha, hmass⟩ := projectionMass_correct UL (U c)
    (fun i j => Q j.val i.val) (fun i => Q c i.val)
    (by intro i j; simpa [UL, realMatrix] using
      (congrArg (fun T : Matrix V V ℝ => T j.val i.val) hU).symm)
    (by intro i; simpa [UL, realMatrix] using
      (congrArg (fun T : Matrix V V ℝ => T c i.val) hU).symm)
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
  have hsum : realMatrix Q = A + B := by
    change realMatrix Q = Matrix.gram ℝ U₁ + Matrix.gram ℝ U₂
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
  have hdiag : A c c = (a : ℝ) := by
    simpa [A, U₁, cutLeft, p, real_inner_self_eq_norm_sq] using hmass
  have hAe : realMatrix (leftMatrix Q c L a) = A :=
    leftMatrix_eq_of_split Q A B hA hB hsum c L a hleft hright hdiag
  have hBe : realMatrix (Q - leftMatrix Q c L a) = B := by
    have he : realMatrix (Q - leftMatrix Q c L a) = realMatrix Q - A := by
      rw [← hAe]
      ext u v
      simp [realMatrix]
    rw [he, hsum]
    abel
  refine ⟨leftMatrix Q c L a, Q - leftMatrix Q c L a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (projectionMass _ _).map _ = _
    rw [ha]
    rfl
  · rw [hAe]
    exact hA
  · rw [hBe]
    exact hB
  · abel
  · intro u v huc huL
    simp [leftMatrix, huc, huL]
  · intro u v huL
    have he : ((Q - leftMatrix Q c L a) u v : ℝ) = 0 := by
      change realMatrix (Q - leftMatrix Q c L a) u v = 0
      rw [hBe]
      exact hright u v huL
    exact_mod_cast he

end UnifiedPSD.RationalEffectiveCut
