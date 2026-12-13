import EdgeLawTransport
import GraphPoweredRetention
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Finite matching laws under injective vertex embeddings

The edge and matching maps are obtained from an actual graph embedding.
When every target edge is in the image, Poisson admissibility is equivalent
to admissibility of the pulled-back vector. This includes deletion or
addition of isolated vertices, without identifying distinct vertex types.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphEmbeddingTransport

open GraphAllocation GraphPairCapacity PoissonRankTwo GeneralPairCapacity
open EdgeLawTransport GraphPoweredRetention GraphReciprocal

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem embedding_edgeCompatible_iff (f : G ↪g H) (e e' : G.edgeSet) :
    EdgeCompatible H (f.mapEdgeSet e) (f.mapEdgeSet e') ↔ EdgeCompatible G e e' := by
  change Disjoint (Sym2.map f e.val).toFinset (Sym2.map f e'.val).toFinset ↔
    Disjoint e.val.toFinset e'.val.toFinset
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.disjoint_left.mp h)
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv', rfl⟩))
  · intro h
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u, hu, huw⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw)
    obtain ⟨v, hv, hvw⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw')
    have huv : u = v := f.injective (huw.trans hvw.symm)
    subst v
    exact Finset.disjoint_left.mp h (Sym2.mem_toFinset.mpr hu) (Sym2.mem_toFinset.mpr hv)

/-- Transport to the target graph, assigning zero to edges outside the image. -/
def mapEmbeddingLaw (f : G ↪g H) (z : G.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z) :
    FinitePoissonLaw (fun s : MatchingState H => s.val)
      (extendByZero f.mapEdgeSet z) := by
  let stateMap : MatchingState G → MatchingState H := fun s =>
    ⟨s.val.map f.mapEdgeSet, by
      intro e he e' he' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he'
      exact (embedding_edgeCompatible_iff f i j).mpr
        (s.property hi hj (fun h => hne (congrArg f.mapEdgeSet h)))⟩
  exact pushforwardLaw (fun s : MatchingState G => s.val.map f.mapEdgeSet)
    (fun s : MatchingState H => s.val) stateMap (fun _ => rfl) _
    (mapLaw f.mapEdgeSet (fun s : MatchingState G => s.val) z law)

/-- Pullback of every sampled matching along the injective edge map. -/
def restrictEmbeddingLaw (f : G ↪g H) (z : H.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState H => s.val) z) :
    FinitePoissonLaw (fun s : MatchingState G => s.val) (fun e => z (f.mapEdgeSet e)) := by
  let stateMap : MatchingState H → MatchingState G := fun s =>
    ⟨restrictState f.mapEdgeSet s.val, by
      intro e he e' he' hne
      apply (embedding_edgeCompatible_iff f e e').mp
      exact s.property ((mem_restrictState f.mapEdgeSet s.val e).mp he)
        ((mem_restrictState f.mapEdgeSet s.val e').mp he')
        (fun h => hne (f.mapEdgeSet.injective h))⟩
  exact pushforwardLaw (fun s : MatchingState H => restrictState f.mapEdgeSet s.val)
    (fun s : MatchingState G => s.val) stateMap (fun _ => rfl) _
    (restrictLaw f.mapEdgeSet (fun s : MatchingState H => s.val) z law)

theorem poissonAdmissible_iff_pullback (f : G ↪g H)
    (hsurj : Function.Surjective f.mapEdgeSet) (z : H.edgeSet → ℝ) :
    PoissonAdmissible H z ↔ PoissonAdmissible G (fun e => z (f.mapEdgeSet e)) := by
  constructor
  · rintro ⟨law⟩
    exact ⟨restrictEmbeddingLaw f z law⟩
  · rintro ⟨law⟩
    have he : extendByZero f.mapEdgeSet (fun e => z (f.mapEdgeSet e)) = z := by
      funext e
      obtain ⟨i, rfl⟩ := hsurj e
      exact extendByZero_apply f.mapEdgeSet _ i
    have hout := mapEmbeddingLaw f (fun e => z (f.mapEdgeSet e)) law
    rw [he] at hout
    exact ⟨hout⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem supported_submatrix (f : G ↪g H) (R : Matrix W W ℝ)
    (hR : SupportedCorrelation H R) :
    SupportedCorrelation G (R.submatrix f f) := by
  refine ⟨hR.1.submatrix f, fun v => hR.2.1 (f v), ?_⟩
  intro u v huv hn
  exact hR.2.2 (f u) (f v) (fun h => huv (f.injective h))
    (fun h => hn (f.map_adj_iff.mp h))

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- Canonical unordered-edge evaluation is compatible with restriction,
even if the two `Sym2.out` representatives choose opposite orientations. -/
theorem poweredEdge_submatrix (f : G ↪g H) (R : Matrix W W ℝ)
    (hR : SupportedCorrelation H R) (r : ℝ) (e : G.edgeSet) :
    poweredEdge G (R.submatrix f f) r e = poweredEdge H R r (f.mapEdgeSet e) := by
  have he : s(f (edgeLeft G e), f (edgeRight G e)) = (f.mapEdgeSet e).val := by
    change s(f (edgeLeft G e), f (edgeRight G e)) = Sym2.map f e.val
    rw [← edge_rep G e, Sym2.map_mk]
  have hpair := (edge_rep H (f.mapEdgeSet e)).trans he.symm
  rcases Sym2.eq_iff.mp hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp only [poweredEdge, Matrix.submatrix_apply, hl, hr]
  · simp only [poweredEdge, Matrix.submatrix_apply, hl, hr]
    rw [supported_symmetric H R hR]

end

end UnifiedPSD.GraphEmbeddingTransport
