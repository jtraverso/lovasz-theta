import LocalMinimumPositive
import EdgeLawTransport
import GraphPoissonThinning

/-! # The local-minimum law with zero-rate edges omitted -/

open scoped BigOperators

namespace UnifiedPSD.LocalMinimumNonnegative

open GraphPairCapacity GraphLocalClockState LocalClockRates LocalMinimumPositive EdgeLawTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def positiveGraph (x : G.edgeSet → ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' {e : G.edgeSet | 0 < x e})

instance (x : G.edgeSet → ℝ) : DecidableRel (positiveGraph G x).Adj := Classical.decRel _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem positiveGraph_le (x : G.edgeSet → ℝ) : positiveGraph G x ≤ G := by
  apply (SimpleGraph.fromEdgeSet_le G).mpr
  rintro s ⟨⟨e, _, rfl⟩, _⟩
  exact e.property

def positiveEmbedding (x : G.edgeSet → ℝ) : (positiveGraph G x).edgeSet ↪ G.edgeSet :=
  subgraphEdgeEmbedding (positiveGraph_le G x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem positiveEmbedding_range (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    e ∈ Set.range (positiveEmbedding G x) ↔ 0 < x e := by
  constructor
  · rintro ⟨f, rfl⟩
    have hf := f.property
    change f.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' {e : G.edgeSet | 0 < x e})).edgeSet at hf
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hf
    obtain ⟨g, hg, hgf⟩ := hf.1
    have heq : positiveEmbedding G x f = g := Subtype.ext hgf.symm
    simpa [heq] using hg
  · intro he
    refine ⟨⟨e.val, ?_⟩, rfl⟩
    rw [positiveGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨e, he, rfl⟩, G.edgeSet_subset_compl_diagSet e.property⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem positiveEmbedding_rate_pos (x : G.edgeSet → ℝ) (e : (positiveGraph G x).edgeSet) :
    0 < x (positiveEmbedding G x e) :=
  (positiveEmbedding_range G x _).mp ⟨e, rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflict_positiveEmbedding (x : G.edgeSet → ℝ)
    (e f : (positiveGraph G x).edgeSet) :
    Conflict G (positiveEmbedding G x e) (positiveEmbedding G x f) ↔
      Conflict (positiveGraph G x) e f := by
  unfold Conflict
  rw [(positiveEmbedding G x).injective.ne_iff]
  rfl

theorem mapped_conflicts (x : G.edgeSet → ℝ) (e : (positiveGraph G x).edgeSet) :
    (conflicts (positiveGraph G x) e).map (positiveEmbedding G x) =
      (conflicts G (positiveEmbedding G x e)).filter (fun f => 0 < x f) := by
  ext f
  constructor
  · intro hf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (conflict_positiveEmbedding G x e j).mpr (Finset.mem_filter.mp hj).2⟩,
      positiveEmbedding_rate_pos G x j⟩
  · intro hf
    obtain ⟨hj, hpos⟩ := Finset.mem_filter.mp hf
    obtain ⟨j, rfl⟩ := (positiveEmbedding_range G x f).mpr hpos
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (conflict_positiveEmbedding G x e j).mp (Finset.mem_filter.mp hj).2⟩, rfl⟩

theorem positive_conflictRate_eq (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (e : (positiveGraph G x).edgeSet) :
    conflictRate (positiveGraph G x) (fun f => x (positiveEmbedding G x f)) e =
      conflictRate G x (positiveEmbedding G x e) := by
  unfold conflictRate
  calc
    _ = ∑ f ∈ (conflicts (positiveGraph G x) e).map (positiveEmbedding G x), x f := by
      rw [Finset.sum_map]
    _ = ∑ f ∈ (conflicts G (positiveEmbedding G x e)).filter (fun f => 0 < x f), x f := by
      rw [mapped_conflicts]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hnot
      have hn : ¬ 0 < x f := fun h => hnot (Finset.mem_filter.mpr ⟨hf, h⟩)
      exact le_antisymm (le_of_not_gt hn) (hx f)

theorem positive_raceMarginal_eq (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (e : (positiveGraph G x).edgeSet) :
    raceMarginal (positiveGraph G x) (fun f => x (positiveEmbedding G x f)) e =
      raceMarginal G x (positiveEmbedding G x e) := by
  unfold raceMarginal raceRate
  rw [positive_conflictRate_eq G x hx e]

theorem extended_marginal_eq (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    extendByZero (positiveEmbedding G x)
      (raceMarginal (positiveGraph G x) (fun f => x (positiveEmbedding G x f))) =
        raceMarginal G x := by
  funext e
  by_cases he : 0 < x e
  · obtain ⟨f, rfl⟩ := (positiveEmbedding_range G x e).mpr he
    rw [extendByZero_apply, positive_raceMarginal_eq G x hx f]
  · have hzero : x e = 0 := le_antisymm (le_of_not_gt he) (hx e)
    rw [extendByZero_eq_zero (positiveEmbedding G x) _
      (fun h => he ((positiveEmbedding_range G x e).mp h))]
    simp [raceMarginal, hzero]

/-- Ignore exactly the zero-rate edges, run the actual exponential-clock
construction, and extend that fixed law to the ambient graph. -/
def localMinimumLaw (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    PoissonRankTwo.FinitePoissonLaw (fun s : MatchingState G => s.val) (raceMarginal G x) := by
  have law := mapGraphLaw (positiveGraph_le G x) _
    (positiveRateLocalMinLaw (positiveGraph G x) (fun f => x (positiveEmbedding G x f))
      (positiveEmbedding_rate_pos G x))
  change PoissonRankTwo.FinitePoissonLaw (fun s : MatchingState G => s.val)
    (extendByZero (positiveEmbedding G x)
      (raceMarginal (positiveGraph G x) (fun f => x (positiveEmbedding G x f)))) at law
  rw [extended_marginal_eq G x hx] at law
  exact law

theorem poissonAdmissible_raceMarginal_nonneg (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    PoissonAdmissible G (raceMarginal G x) := ⟨localMinimumLaw G x hx⟩

theorem poissonAdmissible_below_marginals (x z : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hz : ∀ e, 0 ≤ z e) (hzp : ∀ e, z e ≤ raceMarginal G x e) :
    PoissonAdmissible G z := GraphPoissonThinning.poissonAdmissible_downward G
      (poissonAdmissible_raceMarginal_nonneg G x hx) hz hzp

end

end UnifiedPSD.LocalMinimumNonnegative
