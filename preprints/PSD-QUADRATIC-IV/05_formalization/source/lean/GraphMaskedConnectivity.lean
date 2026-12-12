import GraphBlockGraphs
import FiniteConnectivityAlgorithm

/-! # Connectivity in a masked ambient graph and its induced subtype -/

namespace UnifiedPSD.GraphMaskedConnectivity

open GraphBlockGraphs

variable {V : Type*} (G : SimpleGraph V) (S : Finset V)

theorem walk_to_induced {u v : V} (p : (blockGraph G S).Walk u v) :
    ∀ (hu : u ∈ S) (hv : v ∈ S),
      (G.induce (S : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction p with
  | nil => intro hu hv; exact SimpleGraph.Reachable.rfl
  | @cons u z v huz p ih =>
    intro hu hv
    have ha : (G.induce (S : Set V)).Adj ⟨u,hu⟩ ⟨z,huz.2.2⟩ := huz.1
    exact ha.reachable.trans (ih huz.2.2 hv)

theorem reachable_iff {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (blockGraph G S).Reachable u v ↔
      (G.induce (S : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  constructor
  · rintro ⟨p⟩
    exact walk_to_induced G S p hu hv
  · rintro ⟨p⟩
    let f : G.induce (S : Set V) →g blockGraph G S :=
      { toFun := Subtype.val
        map_rel' := fun {a b} h => ⟨h,a.property,b.property⟩ }
    exact ⟨p.map f⟩

theorem connected_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    FiniteConnectivityAlgorithm.connectedTest (blockGraph G S) u v =
      FiniteConnectivityAlgorithm.connectedTest (G.induce (S : Set V)) ⟨u,hu⟩ ⟨v,hv⟩ := by
  have h : FiniteConnectivityAlgorithm.connectedTest (blockGraph G S) u v = true ↔
      FiniteConnectivityAlgorithm.connectedTest (G.induce (S : Set V)) ⟨u,hu⟩ ⟨v,hv⟩ = true := by
    rw [FiniteConnectivityAlgorithm.connectedTest_eq_true,
      FiniteConnectivityAlgorithm.connectedTest_eq_true]
    exact reachable_iff G S hu hv
  cases h₁ : FiniteConnectivityAlgorithm.connectedTest (blockGraph G S) u v <;>
    cases h₂ : FiniteConnectivityAlgorithm.connectedTest (G.induce (S : Set V)) ⟨u,hu⟩ ⟨v,hv⟩ <;>
    simp_all

end UnifiedPSD.GraphMaskedConnectivity
