import GraphNormalization
import UnifiedPSD.GramSplit
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# A matrix cut extracted from an arbitrary positive semidefinite matrix

The Gram representation is obtained from positive semidefiniteness. Orthogonal
projection then constructs the two PSD matrices; their sum is the input and
their row supports meet only at the chosen cut vertex. Thus this module does
not assume a Gram representation or already supplied local PSD pieces.
-/

open scoped BigOperators MatrixOrder

namespace UnifiedPSD.GraphGramCut

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite real PSD matrix has an actual Euclidean Gram realization. -/
theorem exists_gram_realization (M : Matrix V V ℝ) (hM : M.PosSemidef) :
    ∃ U : V → EuclideanSpace ℝ V, M = Matrix.gram ℝ U := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun v => WithLp.toLp 2 (fun i => B i v), ?_⟩
  rw [hB]
  ext u v
  simp [Matrix.mul_apply, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp,
    dotProduct, mul_comm]

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cutLeft (U : V → H) (c : V) (L : Finset V) (p : H) (v : V) : H :=
  if v = c then p else if v ∈ L then U v else 0

def cutRight (U : V → H) (c : V) (L : Finset V) (q : H) (v : V) : H :=
  if v = c then q else if v ∈ L then 0 else U v

omit [Fintype V] [InnerProductSpace ℝ H] in
theorem cutLeft_add_cutRight (U : V → H) (c : V) (L : Finset V) (p q : H)
    (hpq : p + q = U c) (v : V) :
    cutLeft U c L p v + cutRight U c L q v = U v := by
  by_cases hc : v = c
  · subst v
    simpa [cutLeft, cutRight] using hpq
  · by_cases hL : v ∈ L <;> simp [cutLeft, cutRight, hc, hL]

omit [Fintype V] in
theorem cutLeft_right_inner_zero (U : V → H) (c : V) (L : Finset V)
    (p q : H)
    (hpq : inner ℝ p q = 0)
    (hqL : ∀ u ∈ L, inner ℝ q (U u) = 0)
    (hpR : ∀ v, v ≠ c → v ∉ L → inner ℝ p (U v) = 0)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → inner ℝ (U u) (U v) = 0)
    (u v : V) :
    inner ℝ (cutLeft U c L p u) (cutRight U c L q v) = 0 := by
  by_cases hu : u = c
  · subst u
    by_cases hv : v = c
    · subst v
      simpa [cutLeft, cutRight] using hpq
    · by_cases hvL : v ∈ L
      · simp [cutLeft, cutRight, hv, hvL]
      · simpa [cutLeft, cutRight, hv, hvL] using hpR v hv hvL
  · by_cases huL : u ∈ L
    · by_cases hv : v = c
      · subst v
        simpa [cutLeft, cutRight, hu, huL, real_inner_comm (U u) q] using hqL u huL
      · by_cases hvL : v ∈ L
        · simp [cutLeft, cutRight, hu, huL, hv, hvL]
        · simpa [cutLeft, cutRight, hu, huL, hv, hvL] using hcross u huL v hv hvL
    · simp [cutLeft, hu, huL]

omit [Fintype V] [DecidableEq V] in
theorem gram_add_of_cross_zero (U₁ U₂ : V → H)
    (hcross : ∀ u v, inner ℝ (U₁ u) (U₂ v) = 0) :
    Matrix.gram ℝ (fun v => U₁ v + U₂ v) =
      Matrix.gram ℝ U₁ + Matrix.gram ℝ U₂ := by
  ext u v
  have hr : inner ℝ (U₂ u) (U₁ v) = 0 := by
    rw [real_inner_comm]
    exact hcross v u
  simp [Matrix.gram_apply, inner_add_left, inner_add_right, hcross, hr]

omit [Fintype V] in
/-- Orthogonal projection splits the whole vector family, not only its cut
vector, and proves that the two entire families are mutually orthogonal. -/
theorem exists_orthogonal_cut_families (U : V → H) (c : V) (L : Finset V)
    (hc : c ∉ L)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → inner ℝ (U u) (U v) = 0) :
    ∃ U₁ U₂ : V → H,
      (∀ v, U₁ v + U₂ v = U v) ∧
      (∀ u v, inner ℝ (U₁ u) (U₂ v) = 0) ∧
      (∀ u, u ≠ c → u ∉ L → U₁ u = 0) ∧
      (∀ u, u ∈ L → U₂ u = 0) := by
  let UL : {u : V // u ∈ L} → H := fun u => U u
  let UR : {v : V // v ≠ c ∧ v ∉ L} → H := fun v => U v
  have hLR : ∀ u v, inner ℝ (UL u) (UR v) = 0 := by
    intro u v
    exact hcross u u.property v v.property.1 v.property.2
  obtain ⟨p, q, hpq, _, hq, hp, _, _, hortho, _⟩ :=
    GramSplit.exists_gram_cut_split UL UR (U c) hLR
  refine ⟨cutLeft U c L p, cutRight U c L q,
    cutLeft_add_cutRight U c L p q hpq.symm, ?_, ?_, ?_⟩
  · apply cutLeft_right_inner_zero U c L p q hortho
    · intro u hu
      exact hq ⟨u, hu⟩
    · intro v hvc hvL
      exact hp ⟨v, hvc, hvL⟩
    · exact hcross
  · intro u huc huL
    simp [cutLeft, huc, huL]
  · intro u huL
    have huc : u ≠ c := fun h => hc (h ▸ huL)
    simp [cutRight, huc, huL]

end Inner

/-- A singular PSD matrix with zero cross entries is split by an actual
construction into PSD matrices supported on the two sides of a vertex cut. -/
theorem exists_psd_cut_split (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (c : V) (L : Finset V) (hc : c ∉ L)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → M u v = 0) :
    ∃ A B : Matrix V V ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ M = A + B ∧
      (∀ u v, u ≠ c → u ∉ L → A u v = 0) ∧
      (∀ u v, u ∈ L → B u v = 0) := by
  obtain ⟨U, hU⟩ := exists_gram_realization M hM
  have hcrossU : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → inner ℝ (U u) (U v) = 0 := by
    intro u hu v hvc hvL
    simpa [hU] using hcross u hu v hvc hvL
  obtain ⟨U₁, U₂, hsum, horth, hleft, hright⟩ :=
    exists_orthogonal_cut_families U c L hc hcrossU
  refine ⟨Matrix.gram ℝ U₁, Matrix.gram ℝ U₂,
    Matrix.posSemidef_gram ℝ U₁, Matrix.posSemidef_gram ℝ U₂, ?_, ?_, ?_⟩
  · rw [hU, ← gram_add_of_cross_zero U₁ U₂ horth]
    congr 1
    funext v
    exact (hsum v).symm
  · intro u v huc huL
    simp [hleft u huc huL]
  · intro u v huL
    simp [hright u huL]

end

end UnifiedPSD.GraphGramCut
