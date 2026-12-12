import MaterializedResidualSearch
import FiniteConnectivityAlgorithm

/-! # Graph connectivity through the materialized residual-search program

Zero flow and binary adjacency capacities specialize the same search
machine used by matching. This bridge prepares its use in graph block
preprocessing, without introducing a separate reachability oracle.
-/

namespace UnifiedPSD.GraphResidualConnectivity

open OAI.BinaryMatching

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem search_sound (u : Fin n) (k : ℕ) :
    ∀ v ∈ ResidualSearch.reached (ResidualSearch.search G.Adj u k),G.Reachable u v := by
  induction k with
  | zero =>
    intro v hv
    have hvu : v = u := by simpa [ResidualSearch.search,ResidualSearch.mem_reached,
      ResidualSearch.initial] using hv
    subst v
    exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    intro v hv
    change v ∈ ResidualSearch.reached (ResidualSearch.step G.Adj
      (ResidualSearch.search G.Adj u k)) at hv
    rcases (ResidualSearch.step_reached G.Adj _ v).mp hv with hv | ⟨a,ha,hav⟩
    · exact ih v hv
    · exact (ih a ha).trans hav.reachable

omit [DecidableRel G.Adj] in
theorem walk_in_closed {S : Finset (Fin n)}
    (hS : ResidualSearch.Closed G.Adj S) {u v : Fin n} (p : G.Walk u v) :
    u ∈ S → v ∈ S := by
  induction p with
  | nil => exact id
  | cons hadj p ih => exact fun hu => ih (hS _ hu _ hadj)

theorem search_complete (u v : Fin n) (h : G.Reachable u v) :
    v ∈ ResidualSearch.reached (ResidualSearch.search G.Adj u n) := by
  obtain ⟨p⟩ := h
  exact walk_in_closed G (ResidualSearch.search_closed G.Adj u) p
    (ResidualSearch.source_reached G.Adj u n)

theorem search_iff (u v : Fin n) :
    (ResidualSearch.search G.Adj u n v).isSome = true ↔ G.Reachable u v := by
  rw [← ResidualSearch.mem_reached]
  exact ⟨search_sound G u n v,search_complete G u v⟩

def connected (u v : Fin n) : Bool :=
  (MaterializedResidualSearch.read (MaterializedResidualSearch.search G.Adj u n).1 v).isSome

theorem connected_correct (u v : Fin n) : connected G u v = true ↔ G.Reachable u v := by
  simp only [connected,MaterializedResidualSearch.search_read,search_iff]

theorem connected_eq (u v : Fin n) :
    connected G u v = FiniteConnectivityAlgorithm.connectedTest G u v := by
  have h := (connected_correct G u v).trans
    (FiniteConnectivityAlgorithm.connectedTest_eq_true G u v).symm
  cases h₁ : connected G u v <;>
    cases h₂ : FiniteConnectivityAlgorithm.connectedTest G u v <;> simp_all

def capacity : Matrix (Fin n) (Fin n) ℚ := fun u v => if G.Adj u v then 1 else 0

instance : DecidableRel (fun u v => (0 : ℚ) < capacity G u v) :=
  fun u v => inferInstanceAs (Decidable ((0 : ℚ) < capacity G u v))

theorem residual_eq : (fun u v => (0 : ℚ) < capacity G u v) = G.Adj := by
  funext u v
  apply propext
  by_cases h : G.Adj u v <;> simp [capacity,h]

theorem connected_residual (u v : Fin n) :
    (ResidualSearch.search (fun a b => (0 : ℚ) < capacity G a b) u n v).isSome =
      connected G u v := by
  simp only [residual_eq,connected,MaterializedResidualSearch.search_read]

theorem search_calls (u : Fin n) :
    (MaterializedResidualSearch.search G.Adj u n).2 ≤ n^3 := by
  have h := MaterializedResidualSearch.search_calls G.Adj u n
  convert h using 1
  ring

end UnifiedPSD.GraphResidualConnectivity
