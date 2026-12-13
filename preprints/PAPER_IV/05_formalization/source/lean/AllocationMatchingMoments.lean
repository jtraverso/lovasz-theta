import GraphPoissonAllocation

/-! # Exact matching moments of the independent vertex allocation

This is the literal product-of-endpoint-indicators identity of Lemma 2.1.
The matching hypothesis is a property of the edges, not a moment premise.
-/

open scoped BigOperators

namespace UnifiedPSD.AllocationMatchingMoments

open BlockComposition MatchingGenerating AllocationPrinciple GraphPoissonAllocation

noncomputable section

variable {V E B : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]

omit [DecidableEq E] in
theorem matching_inclusion_exact (p : V → Option B → ℝ)
    (hnorm : ∀ v, ∑ c, p v c = 1) (resources : E → Finset V) (color : E → B)
    (F : Finset E)
    (hmatch : ∀ e ∈ F, ∀ f ∈ F, ∀ v ∈ resources e, v ∈ resources f → e = f) :
    inclusionMass (independentWeight p) (categoricalState resources color) F =
      ∏ e ∈ F, ∏ v ∈ resources e, p v (some (color e)) := by
  rw [categorical_inclusion_exact]
  have hv (v : V) : finiteMass (p v) (vertexDemand resources color F v) =
      ∏ e ∈ F, if v ∈ resources e then p v (some (color e)) else 1 := by
    by_cases hex : ∃ e ∈ F, v ∈ resources e
    · obtain ⟨e, he, hve⟩ := hex
      have hdem : vertexDemand resources color F v = (fun c => c = some (color e)) := by
        funext c
        apply propext
        constructor
        · intro hc
          exact hc e he hve
        · intro hc f hf hvf
          have hfe : f = e := hmatch f hf e he v hvf hve
          simpa only [hfe] using hc
      have hp : (∏ i ∈ F, if v ∈ resources i then p v (some (color i)) else 1) =
          p v (some (color e)) := by
        rw [Finset.prod_eq_single e]
        · simp [hve]
        · intro i hi hie
          have hvi : v ∉ resources i := fun hvi => hie (hmatch i hi e he v hvi hve)
          simp [hvi]
        · intro hn
          exact (hn he).elim
      rw [hdem, hp]
      simp [finiteMass]
    · have hdem (c : Option B) : vertexDemand resources color F v c := by
        intro e he hve
        exact (hex ⟨e, he, hve⟩).elim
      have hp : (∏ e ∈ F, if v ∈ resources e then p v (some (color e)) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro e he
        have hve : v ∉ resources e := fun hve => hex ⟨e, he, hve⟩
        simp [hve]
      simp [finiteMass, hdem, hnorm, hp]
  simp_rw [hv]
  rw [Finset.prod_comm]
  simp

theorem matching_indicator_product (p : V → Option B → ℝ)
    (hnorm : ∀ v, ∑ c, p v c = 1) (resources : E → Finset V) (color : E → B)
    (F : Finset E)
    (hmatch : ∀ e ∈ F, ∀ f ∈ F, ∀ v ∈ resources e, v ∈ resources f → e = f) :
    (∑ choice : V → Option B, independentWeight p choice *
      ∏ e ∈ F, ∏ v ∈ resources e, if choice v = some (color e) then (1 : ℝ) else 0) =
      ∏ e ∈ F, ∏ v ∈ resources e, p v (some (color e)) := by
  rw [← matching_inclusion_exact p hnorm resources color F hmatch]
  unfold inclusionMass
  rw [finiteMass_eq_sum]
  apply Finset.sum_congr rfl
  intro choice _
  by_cases hall : F ⊆ categoricalState resources color choice
  · have hp : (∏ e ∈ F, ∏ v ∈ resources e,
        if choice v = some (color e) then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      apply Finset.prod_eq_one
      intro v hv
      have hc := (Finset.mem_filter.mp (hall he)).2 v hv
      simp [hc]
    simp [hp, hall]
  · obtain ⟨e, he, hen⟩ := Finset.not_subset.mp hall
    have hh : ¬ ∀ v ∈ resources e, choice v = some (color e) := by
      intro hh
      exact hen (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    push Not at hh
    obtain ⟨v, hv, hvc⟩ := hh
    have hpv : (∏ v ∈ resources e,
        if choice v = some (color e) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hv (by simp [hvc])
    have hp : (∏ e ∈ F, ∏ v ∈ resources e,
        if choice v = some (color e) then (1 : ℝ) else 0) = 0 := Finset.prod_eq_zero he hpv
    simp [hp, hall]

/-- Lemma 2.1 for an actual matching of a simple graph and arbitrary block
labels on its edges. The vertex budgets determine the categorical law. -/
theorem graph_matching_endpoint_moment (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : V → B → ℝ) (color : G.edgeSet → B) (F : Finset G.edgeSet)
    (hF : GraphPairCapacity.IsMatching G F) :
    (∑ choice : V → Option B,
      independentWeight (fun v => categoricalWeight (α v)) choice *
        ∏ e ∈ F,
          ((if choice (edgeLeft G e) = some (color e) then (1 : ℝ) else 0) *
           (if choice (edgeRight G e) = some (color e) then (1 : ℝ) else 0))) =
      ∏ e ∈ F, α (edgeLeft G e) (color e) * α (edgeRight G e) (color e) := by
  have hm := (matching_iff_incidence G F).mp hF
  have hh := matching_indicator_product (fun v => categoricalWeight (α v))
    (fun v => categoricalWeight_sum (α v))
    (fun e : G.edgeSet => {edgeLeft G e, edgeRight G e}) color F
    (by intro e he f hf v hve hvf; exact hm e f he hf v hve hvf)
  simpa [Finset.prod_insert, edge_ne, categoricalWeight] using hh

end

end UnifiedPSD.AllocationMatchingMoments
