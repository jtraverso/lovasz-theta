import GraphPairCapacity

/-!
# Transport of finite Poisson laws along injective edge maps

`mapLaw` extends a law by zero to a larger edge type. `restrictLaw` takes the
preimage of every sampled state. Both preserve the actual finite probability
weights and prove the new marginals and all Poisson tests.
-/

open scoped BigOperators

namespace UnifiedPSD.EdgeLawTransport

open PoissonRankTwo GeneralPairCapacity GraphPairCapacity

noncomputable section

variable {E F Ω : Type*} [Fintype E] [Fintype F] [Fintype Ω]
  [DecidableEq E] [DecidableEq F]

def extendByZero (f : E ↪ F) (z : E → ℝ) (j : F) : ℝ :=
  ∑ i, if f i = j then z i else 0

omit [Fintype F] in
theorem extendByZero_apply (f : E ↪ F) (z : E → ℝ) (i : E) :
    extendByZero f z (f i) = z i := by
  simp [extendByZero, f.injective.eq_iff]

omit [Fintype F] [DecidableEq E] in
theorem extendByZero_eq_zero (f : E ↪ F) (z : E → ℝ) {j : F}
    (hj : j ∉ Set.range f) : extendByZero f z j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : f i ≠ j := fun hi => hj ⟨i, hi⟩
  simp [h]

omit [Fintype F] [DecidableEq E] in
theorem extendByZero_nonneg (f : E ↪ F) (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) :
    ∀ j, 0 ≤ extendByZero f z j := by
  intro j
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hz i
  · exact le_refl 0

omit [DecidableEq E] in
theorem extendByZero_pairing (f : E ↪ F) (z : E → ℝ) (a : F → ℝ) :
    (∑ j, extendByZero f z j * a j) = ∑ i, z i * a (f i) :=
  pushforwardWeight_sum f z a

/-- Extension by zero along an injective map of edge types. -/
def mapLaw (f : E ↪ F) (states : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw states z) :
    FinitePoissonLaw (fun ω => (states ω).map f) (extendByZero f z) where
  weight := law.weight
  nonneg := law.nonneg
  normalized := law.normalized
  marginal := by
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [extendByZero_apply]
      simpa only [Finset.mem_map, f.injective.eq_iff, exists_eq_right] using law.marginal i
    · rw [extendByZero_eq_zero f z hj]
      have hnone : ∀ ω, j ∉ (states ω).map f := by
        intro ω h
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        exact hj ⟨i, hi⟩
      simp [hnone]
  poisson := by
    intro a ha
    simp only [Finset.prod_map]
    rw [extendByZero_pairing]
    exact law.poisson (fun i => a (f i)) (fun i => ha (f i))

def restrictState (f : E ↪ F) (s : Finset F) : Finset E :=
  Finset.univ.filter (fun i => f i ∈ s)

omit [Fintype F] [DecidableEq E] in
@[simp] theorem mem_restrictState (f : E ↪ F) (s : Finset F) (i : E) :
    i ∈ restrictState f s ↔ f i ∈ s := by
  simp [restrictState]

omit [Fintype F] [DecidableEq E] in
theorem map_restrictState (f : E ↪ F) (s : Finset F) :
    (restrictState f s).map f = s.filter (fun j => j ∈ Set.range f) := by
  classical
  ext j
  simp only [Finset.mem_map, mem_restrictState, Finset.mem_filter, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, ⟨i, rfl⟩⟩
  · rintro ⟨hj, i, rfl⟩
    exact ⟨i, hj, rfl⟩

omit [Fintype F] in
theorem restrictState_product (f : E ↪ F) (s : Finset F) (a : E → ℝ) :
    (∏ i ∈ restrictState f s, (1 + a i)) =
      ∏ j ∈ s, (1 + extendByZero f a j) := by
  classical
  calc
    _ = ∏ i ∈ restrictState f s, (1 + extendByZero f a (f i)) := by simp only [extendByZero_apply]
    _ = ∏ j ∈ (restrictState f s).map f, (1 + extendByZero f a j) := by
      rw [Finset.prod_map]
    _ = ∏ j ∈ s.filter (fun j => j ∈ Set.range f), (1 + extendByZero f a j) := by
      rw [map_restrictState]
    _ = _ := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro j hj hnot
      have hnonrange : j ∉ Set.range f := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
      simp [extendByZero_eq_zero f a hnonrange]

/-- Restriction along any injective edge map. The all-test bound on the larger
edge type is applied to the activity vector extended by zero. -/
def restrictLaw (f : E ↪ F) (states : Ω → Finset F) (z : F → ℝ)
    (law : FinitePoissonLaw states z) :
    FinitePoissonLaw (fun ω => restrictState f (states ω)) (fun i => z (f i)) where
  weight := law.weight
  nonneg := law.nonneg
  normalized := law.normalized
  marginal := by
    intro i
    simpa only [mem_restrictState] using law.marginal (f i)
  poisson := by
    intro a ha
    simp_rw [restrictState_product]
    have h := law.poisson (extendByZero f a) (extendByZero_nonneg f a ha)
    have hexp : (∑ j, z j * extendByZero f a j) = ∑ i, z (f i) * a i := by
      simpa only [mul_comm] using extendByZero_pairing f a z
    simpa only [hexp] using h

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

def subgraphEdgeEmbedding (hHG : H ≤ G) : H.edgeSet ↪ G.edgeSet where
  toFun e := ⟨e.val, (SimpleGraph.edgeSet_subset_edgeSet.mpr hHG) e.property⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    exact congrArg (fun x : G.edgeSet => x.val) h

/-- A law on an edge subgraph extends to the larger graph by assigning zero
marginal probability to the new edges. -/
def mapGraphLaw (hHG : H ≤ G) (z : H.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState H => s.val) z) :
    FinitePoissonLaw (fun s : MatchingState G => s.val)
      (extendByZero (subgraphEdgeEmbedding hHG) z) := by
  let f := subgraphEdgeEmbedding hHG
  let stateMap : MatchingState H → MatchingState G := fun s =>
    ⟨s.val.map f, by
      intro e he e' he' hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he'
      exact s.property hi hj (fun h => hne (congrArg f h))⟩
  exact pushforwardLaw (fun s : MatchingState H => s.val.map f)
    (fun s : MatchingState G => s.val) stateMap (fun _ => rfl) _
    (mapLaw f (fun s : MatchingState H => s.val) z law)

/-- Restriction to an actual edge subgraph preserves the exact retained
marginals and every Poisson product test. -/
def restrictGraphLaw (hHG : H ≤ G) (z : G.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z) :
    FinitePoissonLaw (fun s : MatchingState H => s.val)
      (fun e => z (subgraphEdgeEmbedding hHG e)) := by
  let f := subgraphEdgeEmbedding hHG
  let stateMap : MatchingState G → MatchingState H := fun s =>
    ⟨restrictState f s.val, by
      intro e he e' he' hne
      exact s.property ((mem_restrictState f s.val e).mp he)
        ((mem_restrictState f s.val e').mp he') (fun h => hne (f.injective h))⟩
  exact pushforwardLaw (fun s : MatchingState G => restrictState f s.val)
    (fun s : MatchingState H => s.val) stateMap (fun _ => rfl) _
    (restrictLaw f (fun s : MatchingState G => s.val) z law)

end

end UnifiedPSD.EdgeLawTransport
