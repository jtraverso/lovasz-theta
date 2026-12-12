import GraphPoissonAllocation
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # The actual local-minimum clock matching and its read-two dependence -/

open scoped BigOperators
open MeasureTheory

namespace UnifiedPSD.GraphLocalClockState

open GraphPairCapacity GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Conflict (e f : G.edgeSet) : Prop := e ≠ f ∧ ¬ EdgeCompatible G e f

instance : DecidableRel (Conflict G) := fun e f => inferInstanceAs
  (Decidable (e ≠ f ∧ ¬ EdgeCompatible G e f))

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflict_symm {e f : G.edgeSet} (h : Conflict G e f) : Conflict G f e :=
  ⟨Ne.symm h.1, fun hc => h.2 hc.symm⟩

def localMinSet (clock : G.edgeSet → ℝ) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => ∀ f, Conflict G e f → clock e < clock f)

theorem localMinSet_matching (clock : G.edgeSet → ℝ) : IsMatching G (localMinSet G clock) := by
  intro e he f hf hef
  by_contra hc
  have he' := (Finset.mem_filter.mp he).2 f ⟨hef, hc⟩
  have hf' := (Finset.mem_filter.mp hf).2 e (conflict_symm G ⟨hef, hc⟩)
  exact (lt_asymm he') hf'

def localMinState (clock : G.edgeSet → ℝ) : MatchingState G :=
  ⟨localMinSet G clock, localMinSet_matching G clock⟩

theorem measurable_localMin_mem (e : G.edgeSet) :
    Measurable (fun clock : G.edgeSet → ℝ => e ∈ localMinSet G clock) := by
  have he : (fun clock : G.edgeSet → ℝ => e ∈ localMinSet G clock) =
      (fun clock => ∀ f, Conflict G e f → clock e < clock f) := by
    funext clock
    simp [localMinSet]
  rw [he]
  apply Measurable.forall
  intro f
  apply Measurable.imp measurable_const
  exact (measurable_pi_apply e).lt (measurable_pi_apply f)

theorem measurable_localMin_fiber (s : MatchingState G) :
    MeasurableSet (localMinState G ⁻¹' {s}) := by
  have he : (localMinState G ⁻¹' {s}) =
      {clock | ∀ e, e ∈ localMinSet G clock ↔ e ∈ s.val} := by
    ext clock
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hv := congrArg Subtype.val h
      change localMinSet G clock = s.val at hv
      rw [hv]
      exact fun _ => Iff.rfl
    · intro h
      apply Subtype.ext
      exact Finset.ext h
  rw [he]
  exact (Measurable.forall (fun e => (measurable_localMin_mem G e).iff measurable_const)).setOf

def incidentIn (S : Finset G.edgeSet) (v : V) : Finset G.edgeSet :=
  S.filter (fun e => v ∈ e.val.toFinset)

omit [Fintype V] [DecidableRel G.Adj] in
theorem incidentIn_card_le_one (S : Finset G.edgeSet) (hS : IsMatching G S) (v : V) :
    (incidentIn G S v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hef
  have he' := Finset.mem_filter.mp he
  have hf' := Finset.mem_filter.mp hf
  exact (Finset.disjoint_left.mp (hS he'.1 hf'.1 hef)) he'.2 hf'.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflicting_subset_endpoints (S : Finset G.edgeSet) (f : G.edgeSet) :
    S.filter (fun e => Conflict G e f) ⊆
      incidentIn G S (edgeLeft G f) ∪ incidentIn G S (edgeRight G f) := by
  intro e he
  have he' := Finset.mem_filter.mp he
  obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp he'.2.2
  rw [edge_toFinset] at hvf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
  rcases hvf with heq | heq
  · subst v
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he'.1, hve⟩)
  · subst v
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he'.1, hve⟩)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Each outside edge affects at most two members of a matching support. -/
theorem conflicting_matching_card_le_two (S : Finset G.edgeSet) (hS : IsMatching G S)
    (f : G.edgeSet) : (S.filter (fun e => Conflict G e f)).card ≤ 2 := by
  have hh := Finset.card_le_card (conflicting_subset_endpoints G S f)
  have hu := Finset.card_union_le (incidentIn G S (edgeLeft G f))
    (incidentIn G S (edgeRight G f))
  have hl := incidentIn_card_le_one G S hS (edgeLeft G f)
  have hr := incidentIn_card_le_one G S hS (edgeRight G f)
  omega

end

end UnifiedPSD.GraphLocalClockState
