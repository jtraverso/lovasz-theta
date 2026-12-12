import GraphGramCut

/-!
# Supported correlation matrices and exact budgets on a graph vertex cut

The two local matrices are extracted from the input matrix. Their graph
supports, diagonal budgets, and zero-safe power identities are proved. This
is the single-cut adapter used by recursive block extraction.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphCutAdapter

open GraphAllocation GraphNormalization GraphGramCut

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def leftGraph (G : SimpleGraph V) (c : V) (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L)
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact G.irrefl h.1⟩

def rightGraph (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ L ∧ v ∉ L
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
private theorem psd_apply_comm {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (u v : V) : A u v = A v u := by
  have he := congrArg (fun T : Matrix V V ℝ => T v u) hA.isHermitian.eq
  simpa using he

omit [Fintype V] in
theorem left_piece_entry (M A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : M = A + B)
    (c : V) (L : Finset V)
    (hleft : ∀ u v, u ≠ c → u ∉ L → A u v = 0)
    (hright : ∀ u v, u ∈ L → B u v = 0)
    {u v : V} (huv : u ≠ v) :
    A u v = if (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L) then M u v else 0 := by
  have hs : M u v = A u v + B u v := congrArg (fun T => T u v) hsum
  by_cases hboth : (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L)
  · rw [ite_eq_left hboth]
    have hb : B u v = 0 := by
      by_cases huc : u = c
      · have hvc : v ≠ c := by intro h; exact huv (huc.trans h.symm)
        have hvL := hboth.2.resolve_left hvc
        rw [psd_apply_comm hB]
        exact hright v u hvL
      · exact hright u v (hboth.1.resolve_left huc)
    linarith
  · rw [ite_eq_right hboth]
    by_cases hu : u = c ∨ u ∈ L
    · have hv : ¬ (v = c ∨ v ∈ L) := fun h => hboth ⟨hu, h⟩
      rw [psd_apply_comm hA]
      exact hleft v u (fun h => hv (Or.inl h)) (fun h => hv (Or.inr h))
    · exact hleft u v (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h))

omit [Fintype V] in
theorem right_piece_entry (M A B : Matrix V V ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : M = A + B)
    (c : V) (L : Finset V)
    (hleft : ∀ u v, u ≠ c → u ∉ L → A u v = 0)
    (hright : ∀ u v, u ∈ L → B u v = 0)
    {u v : V} (huv : u ≠ v) :
    B u v = if u ∉ L ∧ v ∉ L then M u v else 0 := by
  have hs : M u v = A u v + B u v := congrArg (fun T => T u v) hsum
  by_cases hboth : u ∉ L ∧ v ∉ L
  · rw [ite_eq_left hboth]
    have ha : A u v = 0 := by
      by_cases huc : u = c
      · have hvc : v ≠ c := by intro h; exact huv (huc.trans h.symm)
        rw [psd_apply_comm hA]
        exact hleft v u hvc hboth.2
      · exact hleft u v huc hboth.1
    linarith
  · rw [ite_eq_right hboth]
    by_cases hu : u ∈ L
    · exact hright u v hu
    · have hv : v ∈ L := by
        by_contra hv
        exact hboth ⟨hu, hv⟩
      rw [psd_apply_comm hB]
      exact hright v u hv

/-- Actual extraction of the two normalized graph-supported matrices and
their diagonal budgets from one arbitrary supported correlation matrix. -/
theorem exists_normalized_vertex_cut (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : SupportedCorrelation G M) (c : V) (L : Finset V) (hc : c ∉ L)
    (hcut : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → ¬ G.Adj u v) :
    ∃ d₁ d₂ : V → ℝ, ∃ R₁ R₂ : Matrix V V ℝ,
      SupportedCorrelation (leftGraph G c L) R₁ ∧
      SupportedCorrelation (rightGraph G L) R₂ ∧
      (∀ v, 0 ≤ d₁ v ∧ 0 ≤ d₂ v ∧ d₁ v + d₂ v = 1) ∧
      (∀ u v, (leftGraph G c L).Adj u v →
        M u v = Real.sqrt (d₁ u) * Real.sqrt (d₁ v) * R₁ u v) ∧
      (∀ u v, (rightGraph G L).Adj u v →
        M u v = Real.sqrt (d₂ u) * Real.sqrt (d₂ v) * R₂ u v) := by
  have hzero : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → M u v = 0 := by
    intro u hu v hvc hvL
    exact hM.2.2 u v (fun h => hvL (h ▸ hu)) (hcut u hu v hvc hvL)
  obtain ⟨A, B, hA, hB, hsum, hleft, hright⟩ :=
    exists_psd_cut_split M hM.1 c L hc hzero
  have hentryA {u v : V} (huv : u ≠ v) :
      A u v = if (u = c ∨ u ∈ L) ∧ (v = c ∨ v ∈ L) then M u v else 0 :=
    left_piece_entry M A B hA hB hsum c L hleft hright huv
  have hentryB {u v : V} (huv : u ≠ v) :
      B u v = if u ∉ L ∧ v ∉ L then M u v else 0 :=
    right_piece_entry M A B hA hB hsum c L hleft hright huv
  have hzA : ∀ u v, u ≠ v → ¬ (leftGraph G c L).Adj u v → A u v = 0 := by
    intro u v huv hn
    rw [hentryA huv]
    split
    · rename_i hab
      exact hM.2.2 u v huv (fun he => hn ⟨he, hab⟩)
    · rfl
  have hzB : ∀ u v, u ≠ v → ¬ (rightGraph G L).Adj u v → B u v = 0 := by
    intro u v huv hn
    rw [hentryB huv]
    split
    · rename_i hab
      exact hM.2.2 u v huv (fun he => hn ⟨he, hab⟩)
    · rfl
  refine ⟨fun v => A v v, fun v => B v v, normalizedMatrix A, normalizedMatrix B,
    normalizedMatrix_supported (leftGraph G c L) A hA hzA,
    normalizedMatrix_supported (rightGraph G L) B hB hzB, ?_, ?_, ?_⟩
  · intro v
    refine ⟨hA.diag_nonneg, hB.diag_nonneg, ?_⟩
    have hs := congrArg (fun T : Matrix V V ℝ => T v v) hsum
    simpa [hM.2.1] using hs.symm
  · intro u v he
    have ha : A u v = M u v := by rw [hentryA he.1.ne, ite_eq_left he.2]
    rw [← ha]
    exact normalizedMatrix_factorization A hA u v
  · intro u v he
    have hb : B u v = M u v := by rw [hentryB he.1.ne, ite_eq_left he.2]
    rw [← hb]
    exact normalizedMatrix_factorization B hB u v

end

end UnifiedPSD.GraphCutAdapter
