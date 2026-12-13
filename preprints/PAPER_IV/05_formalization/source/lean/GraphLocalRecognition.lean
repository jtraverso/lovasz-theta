import FiniteBoolTests
import BookStructure
import GraphBlockGraphs
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Explicit finite recognition of the two permitted local block classes -/

namespace UnifiedPSD.GraphLocalRecognition

open ChordalBookStructure GraphBlockGraphs

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def hubTest (B : Finset V) (a b : V) : Bool :=
  decide (a ∈ B ∧ b ∈ B ∧ a ≠ b) &&
    FiniteBoolTests.all B (fun u => FiniteBoolTests.all B (fun v =>
      decide (G.Adj u v ↔ u ≠ v ∧ (u = a ∨ u = b ∨ v = a ∨ v = b))))

theorem hubTest_eq_true (B : Finset V) (a b : V) :
    hubTest G B a b = true ↔ BookOn G B a b := by
  rw [hubTest,Bool.and_eq_true,decide_eq_true_eq]
  simp only [FiniteBoolTests.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,hb,hab⟩,h⟩
    exact ⟨ha,hb,hab,h⟩
  · intro h
    exact ⟨⟨h.first_mem,h.second_mem,h.hubs_ne⟩,h.adj_iff⟩

def bookTest (B : Finset V) : Bool := FiniteBoolTests.any B (fun a => FiniteBoolTests.any B (fun b => hubTest G B a b))

theorem bookTest_eq_true (B : Finset V) :
    bookTest G B = true ↔ ∃ a b,BookOn G B a b := by
  simp only [bookTest,FiniteBoolTests.any_eq_true,hubTest_eq_true]
  constructor
  · rintro ⟨a,_,b,_,h⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,h.first_mem,b,h.second_mem,h⟩

def triangleFreeTest (B : Finset V) : Bool :=
  FiniteBoolTests.all B (fun a => FiniteBoolTests.all B (fun b => FiniteBoolTests.all B (fun c =>
    decide (¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)))))

theorem triangleFreeTest_eq_true (B : Finset V) :
    triangleFreeTest G B = true ↔ (blockGraph G B).CliqueFree 3 := by
  simp only [triangleFreeTest,FiniteBoolTests.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h T hT
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := (blockGraph G B).is3Clique_iff.mp hT
    exact h a hab.2.1 b hab.2.2 c hac.2.2 ⟨hab.1,hac.1,hbc.1⟩
  · intro h a ha b hb c hc habc
    apply h {a,b,c}
    exact (blockGraph G B).is3Clique_iff.mpr
      ⟨a,b,c,⟨habc.1,ha,hb⟩,⟨habc.2.1,ha,hc⟩,⟨habc.2.2,hb,hc⟩,rfl⟩

def permittedTest (B : Finset V) : Bool := bookTest G B || triangleFreeTest G B

theorem permittedTest_eq_true (B : Finset V) :
    permittedTest G B = true ↔ (∃ a b,BookOn G B a b) ∨ (blockGraph G B).CliqueFree 3 := by
  simp [permittedTest,bookTest_eq_true,triangleFreeTest_eq_true]

end UnifiedPSD.GraphLocalRecognition
