import BinaryBookScores
import ConstructiveAllocationDP

/-! # A polynomial binary implementation of the concrete book selector -/

namespace UnifiedPSD.BinaryBookSelection
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask BinaryBookScores

attribute [local irreducible] WordList.mapWith BinaryRationalArgmax.run BinaryBookCandidates.run

noncomputable def record (x : Word) : Word := pairBits (score x,discardPrefix x)
noncomputable def record_computes : PolyComputes record := score_computes.pair discardPrefix_computes
noncomputable def records (x : Word) : Word := mapWith record (pairBits (x,
  BinaryBookCandidates.run (candidateInput x)))
noncomputable def records_computes : PolyComputes records :=
  (id_computes.pair (candidateInput_computes.comp BinaryBookCandidates.run_computes)).comp
    (mapWith_computes record_computes)

theorem records_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    records (input W B a b p t F0 F1) = encode
      ((ConcreteBookState.candidateList a b (B \ {a,b}) p t).map
        (BinaryRationalArgmax.code (AllocationMessages.chargedLocal B p (localValue W a b) F0 F1) maskCode)) := by
  rw [records,candidateInput_input,BinaryBookCandidates.run_input,mapWith_encode,List.map_map]
  congr 1
  apply List.map_congr_left
  intro S _
  simp only [Function.comp_apply,record,score_input,discardPrefix_pairBits,BinaryRationalArgmax.code]

noncomputable def best : Word → Word := BinaryRationalArgmax.run ∘ records
noncomputable def best_computes : PolyComputes best := records_computes.comp BinaryRationalArgmax.run_computes
noncomputable def run (x : Word) : Word := if best x = [] then
  BinaryBookCandidates.parentMask (candidateInput x) else discardPrefix (best x)
noncomputable def run_computes : PolyComputes run := by
  have h := (best_computes.comp isEmpty_computes).cond
    (candidateInput_computes.comp BinaryBookCandidates.parentMask_computes)
    (best_computes.comp discardPrefix_computes)
  change PolyComputes (fun x => if best x = [] then
    BinaryBookCandidates.parentMask (candidateInput x) else discardPrefix (best x))
  simpa only [Function.comp_apply,decide_eq_true_eq] using h

theorem run_input {n : ℕ} (W : Fin n → Fin n → ℚ) (B : Finset (Fin n))
    (a b p : Fin n) (t : Bool) (F0 F1 : Fin n → ℚ) :
    run (input W B a b p t F0 F1) = maskCode
      (ConcreteBookState.selectState a b B p t (localValue W a b) F0 F1) := by
  rw [run,best,Function.comp_apply,records_input,BinaryRationalArgmax.run_code,
    candidateInput_input,BinaryBookCandidates.parentMask_input]
  unfold ConcreteBookState.selectState
  cases h : (ConcreteBookState.candidateList a b (B \ {a,b}) p t).argmax
      (AllocationMessages.chargedLocal B p (localValue W a b) F0 F1) with
  | none => rfl
  | some S =>
    simp only [BinaryRationalArgmax.optionCode,Option.getD_some]
    exact (ite_eq_right (BinaryRationalArgmax.code_ne_nil
      (AllocationMessages.chargedLocal B p (localValue W a b) F0 F1) maskCode S)).trans
        (discardPrefix_pairBits _ _)

theorem run_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B : Finset (Fin n)} {a b p : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (hp : p ∈ B)
    (t : Bool) (F0 F1 : Fin n → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    let S := ConcreteBookState.selectState a b B p t
      (localValue (BookPaddedWeights.edgeWeight G w) a b) F0 F1
    run (input (BookPaddedWeights.edgeWeight G w) B a b p t F0 F1) = maskCode S ∧
      S ∈ AllocationMessages.blockStates B p t ∧ S.card ≤ 5 ∧
      AllocationMessages.blockMessage B p hp t
          (localValue (BookPaddedWeights.edgeWeight G w) a b) F0 F1 =
        ConstructiveAllocationDP.localScore B p
          (localValue (BookPaddedWeights.edgeWeight G w) a b) F0 F1 S := by
  dsimp only
  refine ⟨run_input _ B a b p t F0 F1,?_⟩
  exact ConcreteBookState.selectState_correct G (fun e => (w e : ℝ)) hbook hp t _ F0 F1
    (fun S hS => by
      rw [localValue_eq G w hbook hS]
      exact BookPaddedOptimizer.value_eq_selectedValue G w hbook S hS) hfree

end UnifiedPSD.BinaryBookSelection
