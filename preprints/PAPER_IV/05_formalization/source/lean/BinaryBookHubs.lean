import BinaryGraphRecognition
import BinaryWordProduct

/-! # Finding actual book hubs by a polynomial binary scan -/

namespace UnifiedPSD.BinaryBookHubs

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.Find.run WordList.Indices.run BinaryWordProduct.run
  BinaryGraphRecognition.hub

noncomputable def pairTable (x : Word) : Word :=
  BinaryWordProduct.run (pairBits (Indices.run (extractPrefix x),Indices.run (extractPrefix x)))
noncomputable def pairTable_computes : PolyComputes pairTable :=
  ((extractPrefix_computes.comp Indices.run_computes).pair
    (extractPrefix_computes.comp Indices.run_computes)).comp BinaryWordProduct.run_computes

def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a => (List.finRange n).map (fun b => (a,b)))
def pairCode {n : ℕ} (p : Fin n × Fin n) : Word := pairBits (p.1.val.bits,p.2.val.bits)

theorem pairTable_input {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)) :
    pairTable (BinaryGraphMask.input A S) = encode ((pairs n).map pairCode) := by
  unfold pairTable
  simp only [BinaryGraphMask.input,extractPrefix_pairBits,RationalMatrix.encode,indices_ofFn]
  rw [List.ofFn_eq_map]
  exact BinaryWordProduct.run_map (List.finRange n) (List.finRange n)
    (fun v => v.val.bits) (fun v => v.val.bits)

noncomputable def run (x : Word) : Word :=
  Find.run BinaryGraphRecognition.hub (pairBits (x,pairTable x))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair pairTable_computes).comp
    (Find.run_computes BinaryGraphRecognition.hub_computes)

def chosen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    Option (Fin n × Fin n) := (pairs n).find? (fun p => GraphLocalRecognition.hubTest G B p.1 p.2)

theorem run_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    run (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B) =
      Find.optionEncode ((chosen G B).map pairCode) := by
  rw [run,pairTable_input,Find.run_encode,List.find?_map]
  congr 1
  congr 1
  unfold chosen
  apply congrArg (fun f => (pairs n).find? f)
  funext p
  exact BinaryGraphRecognition.hub_graph G B p.1 p.2

theorem chosen_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) {p : Fin n × Fin n} (h : chosen G B = some p) :
    ChordalBookStructure.BookOn G B p.1 p.2 := by
  have ht : (fun q : Fin n × Fin n => GraphLocalRecognition.hubTest G B q.1 q.2) p = true :=
    List.find?_some (p := fun q : Fin n × Fin n => GraphLocalRecognition.hubTest G B q.1 q.2) h
  exact (GraphLocalRecognition.hubTest_eq_true G B p.1 p.2).mp ht

theorem chosen_none_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    chosen G B = none ↔ GraphLocalRecognition.bookTest G B = false := by
  rw [chosen,List.find?_eq_none,Bool.eq_false_iff]
  constructor
  · intro h hb
    obtain ⟨a,b,hbook⟩ := (GraphLocalRecognition.bookTest_eq_true G B).mp hb
    have hm : (a,b) ∈ pairs n := by simp [pairs]
    have hf := h (a,b) hm
    have ht := (GraphLocalRecognition.hubTest_eq_true G B a b).mpr hbook
    exact hf ht
  · intro h p _ hp
    apply h
    exact (GraphLocalRecognition.bookTest_eq_true G B).mpr
      ⟨p.1,p.2,(GraphLocalRecognition.hubTest_eq_true G B p.1 p.2).mp hp⟩

end UnifiedPSD.BinaryBookHubs
