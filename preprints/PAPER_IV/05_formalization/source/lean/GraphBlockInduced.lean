import GraphBlockGraphs
import GraphEmbeddingTransport

/-!
# Spanning block graphs and the induced graph on the block vertices

Restriction and identity extension are proved on actual PSD matrices.
The graph embedding induces a bijection of edges and transports every
finite matching law. Thus the retention factors and their suprema coincide
for a block represented with ambient isolated vertices and the usual
induced graph on the block vertex type.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphBlockInduced

open GraphAllocation GraphPairCapacity GraphRetention GraphPoweredRetention
open GraphReciprocal GraphBlockGraphs GraphEmbeddingTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def subtypeInclusion (S : Finset V) : Matrix V ↥S ℝ :=
  fun u i => if u = i.val then 1 else 0

def identityExtension (S : Finset V) (T : Matrix ↥S ↥S ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => if v ∈ S then 0 else 1) +
    subtypeInclusion S * T * (subtypeInclusion S).conjTranspose

omit [Fintype V] in
theorem inclusion_mul_entry (S : Finset V) (T : Matrix ↥S ↥S ℝ) (u : V) (j : ↥S) :
    (subtypeInclusion S * T) u j = if hu : u ∈ S then T ⟨u, hu⟩ j else 0 := by
  by_cases hu : u ∈ S
  · have he (i : ↥S) : u = i.val ↔ i = ⟨u, hu⟩ := by
      constructor
      · intro h
        exact Subtype.ext h.symm
      · intro h
        exact (congrArg Subtype.val h).symm
    simp [Matrix.mul_apply, subtypeInclusion, he, hu]
  · have he (i : ↥S) : u ≠ i.val := by
      intro h
      exact hu (h ▸ i.property)
    simp [Matrix.mul_apply, subtypeInclusion, he, hu]

omit [Fintype V] in
theorem inclusion_congruence_entry (S : Finset V) (T : Matrix ↥S ↥S ℝ) (u v : V) :
    (subtypeInclusion S * T * (subtypeInclusion S).conjTranspose) u v =
      if hu : u ∈ S then if hv : v ∈ S then T ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [inclusion_mul_entry]
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · have he (i : ↥S) : v = i.val ↔ i = ⟨v, hv⟩ := by
        constructor
        · intro h
          exact Subtype.ext h.symm
        · intro h
          exact (congrArg Subtype.val h).symm
      simp [hu, hv, Matrix.conjTranspose_apply, subtypeInclusion, he, mul_ite]
    · have he (i : ↥S) : v ≠ i.val := by
        intro h
        exact hv (h ▸ i.property)
      simp [hu, hv, Matrix.conjTranspose_apply, subtypeInclusion, he]
  · simp [hu]

omit [Fintype V] in
theorem identityExtension_entry (S : Finset V) (T : Matrix ↥S ↥S ℝ) (u v : V) :
    identityExtension S T u v =
      if hu : u ∈ S then if hv : v ∈ S then T ⟨u, hu⟩ ⟨v, hv⟩ else 0
      else if u = v then 1 else 0 := by
  unfold identityExtension
  rw [Matrix.add_apply, inclusion_congruence_entry]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [hu, hv, Matrix.diagonal_apply]

omit [Fintype V] in
theorem identityExtension_on_subtype (S : Finset V) (T : Matrix ↥S ↥S ℝ) (u v : ↥S) :
    identityExtension S T u.val v.val = T u v := by
  simp only [identityExtension_entry, u.property, v.property, dite_true]

omit [Fintype V] in
theorem identityExtension_restrict (S : Finset V) (T : Matrix ↥S ↥S ℝ) :
    (identityExtension S T).submatrix Subtype.val Subtype.val = T := by
  ext u v
  exact identityExtension_on_subtype S T u v

theorem identityExtension_posSemidef (S : Finset V) (T : Matrix ↥S ↥S ℝ)
    (hT : T.PosSemidef) : (identityExtension S T).PosSemidef := by
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.diagonal
    intro v
    change (0 : ℝ) ≤ if v ∈ S then 0 else 1
    split <;> norm_num
  · exact hT.mul_mul_conjTranspose_same (subtypeInclusion S)

theorem identityExtension_supported (G : SimpleGraph V) (S : Finset V)
    (T : Matrix ↥S ↥S ℝ) (hT : SupportedCorrelation (G.induce (S : Set V)) T) :
    SupportedCorrelation (blockGraph G S) (identityExtension S T) := by
  refine ⟨identityExtension_posSemidef S T hT.1, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · simpa only [identityExtension_entry, hv, dite_true] using hT.2.1 ⟨v, hv⟩
    · simp [identityExtension_entry, hv]
  · intro u v huv hn
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · rw [identityExtension_entry, dite_eq_left hu, dite_eq_left hv]
        exact hT.2.2 ⟨u, hu⟩ ⟨v, hv⟩
          (fun h => huv (congrArg Subtype.val h)) (fun h => hn ⟨h, hu, hv⟩)
      · simp [identityExtension_entry, hu, hv]
    · simp [identityExtension_entry, hu, huv]

def inducedBlockEmbedding (G : SimpleGraph V) (S : Finset V) :
    G.induce (S : Set V) ↪g blockGraph G S where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by
    intro u v
    change (G.Adj u.val v.val ∧ u.val ∈ S ∧ v.val ∈ S) ↔ G.Adj u.val v.val
    exact ⟨fun h => h.1, fun h => ⟨h, u.property, v.property⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem inducedBlockEmbedding_edges_surjective (G : SimpleGraph V) (S : Finset V) :
    Function.Surjective (inducedBlockEmbedding G S).mapEdgeSet := by
  intro e
  have hadj : (blockGraph G S).Adj (edgeLeft (blockGraph G S) e)
      (edgeRight (blockGraph G S) e) := by
    apply (blockGraph G S).mem_edgeSet.mp
    rw [edge_rep]
    exact e.property
  let u : ↥S := ⟨edgeLeft (blockGraph G S) e, hadj.2.1⟩
  let v : ↥S := ⟨edgeRight (blockGraph G S) e, hadj.2.2⟩
  let a : (G.induce (S : Set V)).edgeSet := ⟨s(u, v), hadj.1⟩
  refine ⟨a, Subtype.ext ?_⟩
  change Sym2.map Subtype.val s(u, v) = e.val
  rw [Sym2.map_mk]
  exact edge_rep (blockGraph G S) e

variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

/-- The exact factor set is invariant under the ambient isolated vertices. -/
theorem retentionFactors_blockGraph_eq_induce (r : ℝ) :
    retentionFactors (blockGraph G S) (poweredImage (blockGraph G S) r) =
      retentionFactors (G.induce (S : Set V)) (poweredImage (G.induce (S : Set V)) r) := by
  let f := inducedBlockEmbedding G S
  have hsurj := inducedBlockEmbedding_edges_surjective G S
  ext t
  rw [mem_powered_retentionFactors_iff, mem_powered_retentionFactors_iff]
  constructor
  · rintro ⟨ht₀, ht₁, ht⟩
    refine ⟨ht₀, ht₁, ?_⟩
    intro T hT
    let R := identityExtension S T
    have hR : SupportedCorrelation (blockGraph G S) R := identityExtension_supported G S T hT
    have hout := (poissonAdmissible_iff_pullback f hsurj
      (fun e => t * poweredEdge (blockGraph G S) R r e)).mp (ht R hR)
    have hres : R.submatrix f f = T := identityExtension_restrict S T
    have he (e : (G.induce (S : Set V)).edgeSet) :
        poweredEdge (blockGraph G S) R r (f.mapEdgeSet e) =
          poweredEdge (G.induce (S : Set V)) T r e := by
      rw [← poweredEdge_submatrix f R hR, hres]
    simpa only [he] using hout
  · rintro ⟨ht₀, ht₁, ht⟩
    refine ⟨ht₀, ht₁, ?_⟩
    intro R hR
    apply (poissonAdmissible_iff_pullback f hsurj
      (fun e => t * poweredEdge (blockGraph G S) R r e)).mpr
    have hout := ht (R.submatrix f f) (supported_submatrix f R hR)
    simpa only [poweredEdge_submatrix f R hR r] using hout

/-- The block retention constant is the one on the usual induced graph. -/
theorem kappa_blockGraph_eq_induce (r : ℝ) :
    kappa (blockGraph G S) r = kappa (G.induce (S : Set V)) r := by
  unfold kappa retentionConstant
  rw [retentionFactors_blockGraph_eq_induce]

end

end UnifiedPSD.GraphBlockInduced
