import BinaryGraphMask
import OAI.Combinatorics.KMedianRecovery.Encoding.Words

/-! # Polynomial adjacency queries in the shared graph-and-mask encoding -/

namespace UnifiedPSD.BinaryGraphQuery
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open BinaryFiniteBool

attribute [local irreducible] RationalMatrix.getEntry BinaryRational.leWords

variable {n : ℕ}

def input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) (u v : Fin n) : Word :=
  pairBits (BinaryGraphMask.input A S,pairBits (u.val.bits,v.val.bits))

def matrixWord : Word → Word := extractPrefix ∘ extractPrefix
def firstWord : Word → Word := extractPrefix ∘ discardPrefix
def secondWord : Word → Word := discardPrefix ∘ discardPrefix

noncomputable def matrixWord_computes : PolyComputes matrixWord :=
  extractPrefix_computes.comp extractPrefix_computes
noncomputable def firstWord_computes : PolyComputes firstWord :=
  discardPrefix_computes.comp extractPrefix_computes
noncomputable def secondWord_computes : PolyComputes secondWord :=
  discardPrefix_computes.comp discardPrefix_computes

noncomputable def entryWord (x : Word) : Word :=
  RationalMatrix.getEntry (pairBits (pairBits (matrixWord x,firstWord x),secondWord x))

noncomputable def entryWord_computes : PolyComputes entryWord :=
  ((matrixWord_computes.pair firstWord_computes).pair secondWord_computes).comp
    RationalMatrix.getEntry_computes

noncomputable def nonpositive (x : Word) : Bool := decide (BinaryRational.decode (entryWord x) ≤ 0)

noncomputable def nonpositive_computes : PolyComputes (fun x => [nonpositive x]) := by
  have h := ((RatOps.ofWords entryWord_computes).pair (RatOps.const 0)).comp
    BinaryRational.leWords_computes
  simpa only [nonpositive,Function.comp_def,BinaryRational.leWords_pair] using h

noncomputable def adjacent (x : Word) : Bool := !nonpositive x

noncomputable def adjacent_computes : PolyComputes (fun x => [adjacent x]) :=
  not_computes nonpositive_computes

theorem adjacent_input (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) (u v : Fin n) :
    adjacent (input A S u v) = decide (0 < A u v) := by
  simp only [adjacent,nonpositive,entryWord,matrixWord,firstWord,secondWord,input,
    BinaryGraphMask.input,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.getEntry_encode,BinaryRational.decode_encode,← decide_not,not_le]

theorem adjacent_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (u v : Fin n) :
    adjacent (input (GraphResidualConnectivity.capacity G) S u v) = decide (G.Adj u v) := by
  rw [adjacent_input]
  by_cases h : G.Adj u v <;> simp [GraphResidualConnectivity.capacity,h]

end UnifiedPSD.BinaryGraphQuery
