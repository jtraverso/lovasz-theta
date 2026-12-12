import GraphEmbeddingTransport

/-! # Retention is antitone under induced graph embeddings

The matrix extension below adds independent identity coordinates outside
an embedding. Restricting a target matching law proves the inequality for
the actual retention constants, with no supplied extension hypothesis.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphEmbeddingRetention

open GraphAllocation GraphPairCapacity GraphPoweredRetention GraphEmbeddingTransport

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def inclusion (f : V ↪ W) : Matrix W V ℝ := fun u i => if u = f i then 1 else 0

def identityExtension (f : V ↪ W) (T : Matrix V V ℝ) : Matrix W W ℝ :=
  Matrix.diagonal (fun u => if u ∈ Set.range f then 0 else 1) +
    inclusion f * T * (inclusion f).conjTranspose

omit [Fintype W] in
theorem inclusion_mul_image (f : V ↪ W) (T : Matrix V V ℝ) (i j : V) :
    (inclusion f * T) (f i) j = T i j := by
  simp [Matrix.mul_apply, inclusion, f.injective.eq_iff]

omit [Fintype W] in
theorem congruence_image (f : V ↪ W) (T : Matrix V V ℝ) (i j : V) :
    (inclusion f * T * (inclusion f).conjTranspose) (f i) (f j) = T i j := by
  rw [Matrix.mul_apply]
  simp_rw [inclusion_mul_image]
  simp [Matrix.conjTranspose_apply, inclusion, f.injective.eq_iff]

omit [Fintype W] [DecidableEq V] in
theorem congruence_off_left (f : V ↪ W) (T : Matrix V V ℝ) (u v : W)
    (hu : u ∉ Set.range f) : (inclusion f * T * (inclusion f).conjTranspose) u v = 0 := by
  have hn : ∀ i, u ≠ f i := fun i h => hu ⟨i, h.symm⟩
  simp [Matrix.mul_apply, inclusion, hn]

omit [Fintype W] [DecidableEq V] in
theorem congruence_off_right (f : V ↪ W) (T : Matrix V V ℝ) (u v : W)
    (hv : v ∉ Set.range f) : (inclusion f * T * (inclusion f).conjTranspose) u v = 0 := by
  have hn : ∀ i, v ≠ f i := fun i h => hv ⟨i, h.symm⟩
  simp [Matrix.mul_apply, inclusion, hn]

omit [Fintype W] in
theorem identityExtension_on_image (f : V ↪ W) (T : Matrix V V ℝ) (i j : V) :
    identityExtension f T (f i) (f j) = T i j := by
  simp only [identityExtension, Matrix.add_apply, congruence_image]
  simp [Matrix.diagonal_apply]

omit [DecidableEq V] in
theorem identityExtension_posSemidef (f : V ↪ W) (T : Matrix V V ℝ)
    (hT : T.PosSemidef) : (identityExtension f T).PosSemidef := by
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.diagonal
    intro u
    change (0 : ℝ) ≤ if u ∈ Set.range f then 0 else 1
    split <;> norm_num
  · exact hT.mul_mul_conjTranspose_same (inclusion f)

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem identityExtension_supported (f : G ↪g H) (T : Matrix V V ℝ)
    (hT : SupportedCorrelation G T) :
    SupportedCorrelation H (identityExtension f.toEmbedding T) := by
  refine ⟨identityExtension_posSemidef f.toEmbedding T hT.1, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ Set.range f.toEmbedding
    · obtain ⟨i, rfl⟩ := hu
      rw [identityExtension_on_image]
      exact hT.2.1 i
    · simp only [identityExtension, Matrix.add_apply,
        congruence_off_left f.toEmbedding T u u hu]
      rw [Matrix.diagonal_apply_eq]
      rw [ite_eq_right hu, add_zero]
  · intro u v huv hn
    by_cases hu : u ∈ Set.range f.toEmbedding
    · obtain ⟨i, rfl⟩ := hu
      by_cases hv : v ∈ Set.range f.toEmbedding
      · obtain ⟨j, rfl⟩ := hv
        rw [identityExtension_on_image]
        exact hT.2.2 i j (fun h => huv (congrArg f h))
          (fun h => hn (f.map_adj_iff.mpr h))
      · simp only [identityExtension, Matrix.add_apply,
          congruence_off_right f.toEmbedding T _ v hv]
        simp [Matrix.diagonal_apply]
    · simp only [identityExtension, Matrix.add_apply,
        congruence_off_left f.toEmbedding T u v hu]
      simp [huv]

/-- Induced graph embeddings can only decrease the retention factor. -/
theorem kappa_antitone (f : G ↪g H) (r : ℝ) : kappa H r ≤ kappa G r := by
  apply (le_kappa_iff G r (kappa H r) (kappa_nonneg H r) (kappa_le_one H r)).mpr
  intro T hT
  let R := identityExtension f.toEmbedding T
  have hR := identityExtension_supported f T hT
  obtain ⟨law⟩ := (le_kappa_iff H r (kappa H r) (kappa_nonneg H r) (kappa_le_one H r)).mp
    le_rfl R hR
  have hlaw := restrictEmbeddingLaw f (fun e => kappa H r * poweredEdge H R r e) law
  have heq : (fun e => kappa H r * poweredEdge H R r (f.mapEdgeSet e)) =
      fun e => kappa H r * poweredEdge G T r e := by
    funext e
    congr 1
    rw [← poweredEdge_submatrix f R hR r e]
    have hrestrict : R.submatrix f f = T := by
      ext i j
      exact identityExtension_on_image f.toEmbedding T i j
    rw [hrestrict]
  rw [heq] at hlaw
  exact ⟨hlaw⟩

end

end UnifiedPSD.GraphEmbeddingRetention
