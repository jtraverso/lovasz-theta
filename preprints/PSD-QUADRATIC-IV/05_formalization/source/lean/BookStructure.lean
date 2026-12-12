import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-! The elementary induced-book structure, independent of chordal obstructions.
Extracted verbatim from ChordalBookStructure; namespace and proofs are unchanged. -/

namespace UnifiedPSD.ChordalBookStructure

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The induced graph on S is a book with central vertices a and b. -/
structure BookOn (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop where
  first_mem : a ∈ S
  second_mem : b ∈ S
  hubs_ne : a ≠ b
  adj_iff : ∀ u ∈ S, ∀ v ∈ S,
    G.Adj u v ↔ u ≠ v ∧ (u = a ∨ u = b ∨ v = a ∨ v = b)

omit [DecidableEq V] in
theorem BookOn.swap {S : Finset V} {a b : V} (h : BookOn G S a b) :
    BookOn G S b a := by
  refine ⟨h.second_mem, h.first_mem, h.hubs_ne.symm, ?_⟩
  intro u hu v hv
  rw [h.adj_iff u hu v hv]
  tauto

omit [DecidableEq V] in
theorem BookOn.hubs_adj {S : Finset V} {a b : V} (h : BookOn G S a b) :
    G.Adj a b := (h.adj_iff a h.first_mem b h.second_mem).mpr ⟨h.hubs_ne, by tauto⟩

omit [DecidableEq V] in
theorem BookOn.first_adj {S : Finset V} {a b u : V} (h : BookOn G S a b)
    (hu : u ∈ S) (hne : a ≠ u) : G.Adj a u :=
  (h.adj_iff a h.first_mem u hu).mpr ⟨hne, by tauto⟩

end UnifiedPSD.ChordalBookStructure
