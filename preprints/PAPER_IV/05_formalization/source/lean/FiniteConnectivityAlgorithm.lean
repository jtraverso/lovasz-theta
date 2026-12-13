import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Finite connectivity by iterated pair tables

Each stage stores its entire finite table before constructing the next
one. The algorithm enumerates ordered vertex pairs and one intermediate
vertex, never walks or subsets. It is an intentionally simple polynomial
alternative to an optimized breadth-first or Warshall implementation.
-/

namespace UnifiedPSD.FiniteConnectivityAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def nextTable (R : Finset (V × V)) : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 = p.2 ∨ ∃ z,G.Adj p.1 z ∧ (z,p.2) ∈ R)

def reachTable : ℕ → Finset (V × V)
  | 0 => Finset.univ.filter (fun p => p.1 = p.2)
  | k + 1 => nextTable G (reachTable k)

theorem mem_nextTable (R : Finset (V × V)) (u v : V) :
    (u,v) ∈ nextTable G R ↔ u = v ∨ ∃ z,G.Adj u z ∧ (z,v) ∈ R := by
  simp [nextTable]

theorem mem_reachTable (k : ℕ) (u v : V) :
    (u,v) ∈ reachTable G k ↔ ∃ p : G.Walk u v,p.length ≤ k := by
  induction k generalizing u v with
  | zero =>
    simp only [reachTable,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro he
      subst v
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => rfl
      | cons h p => simp at hp
  | succ k ih =>
    rw [reachTable,mem_nextTable]
    constructor
    · rintro (he | ⟨z,huz,hzv⟩)
      · subst v
        exact ⟨.nil,by simp⟩
      · obtain ⟨p,hp⟩ := (ih z v).mp hzv
        exact ⟨.cons huz p,by simpa using Nat.add_le_add_right hp 1⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons x z v hxz p =>
        exact Or.inr ⟨z,hxz,(ih z v).mpr ⟨p,by simpa using hp⟩⟩

/-- After n stages the table is exactly ordinary reachability. Only the
existence of a simple path shorter than n is used in the correctness proof. -/
theorem reachTable_correct (u v : V) :
    (u,v) ∈ reachTable G (Fintype.card V) ↔ G.Reachable u v := by
  rw [mem_reachTable]
  constructor
  · rintro ⟨p,_⟩
    exact ⟨p⟩
  · intro h
    obtain ⟨k,p,hp⟩ := (G.reachable_iff_exists_finsetWalkLength_nonempty u v).mp h
    exact ⟨p,(le_of_eq (G.mem_finsetWalkLength_iff.mp hp)).trans (Nat.le_of_lt k.isLt)⟩

def connectedTest (u v : V) : Bool := decide ((u,v) ∈ reachTable G (Fintype.card V))

@[simp] theorem connectedTest_eq_true (u v : V) :
    connectedTest G u v = true ↔ G.Reachable u v := by
  simp only [connectedTest,decide_eq_true_eq,reachTable_correct]

theorem reachTable_card (k : ℕ) : (reachTable G k).card ≤ (Fintype.card V) ^ 2 := by
  have hh := Finset.card_le_univ (reachTable G k)
  simpa only [Fintype.card_prod,pow_two] using hh

end UnifiedPSD.FiniteConnectivityAlgorithm
