import BinaryTerminalCutMachine
import BinaryCutContraction
import BinaryOddRecursion
import BinaryRecursiveMachine

/-! # Concrete binary callbacks for the odd-cut command stack -/

namespace UnifiedPSD.BinaryOddCallbacks

open OAI.BinaryMatching OAI.BinaryMatching.CutAlgebra OAI.BinaryMatching.OddCutParity
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryGraphMask (maskCode)
open BinaryOddRecursion (Arg Join)

abbrev Word := List Bool

attribute [local irreducible] BinaryTerminalCutMachine.run BinaryTerminalCutMachine.emptyMask
  BinaryCutContraction.run BinaryGraphMaskOps.complement BinaryGraphMaskOps.intersection
  BinaryGraphMaskOps.outside BinaryGraphMaskOps.lift BinaryCutCapacity.run

variable {n : ℕ}

def argCode (a : Arg n) : Word := BinaryTerminalCutMachine.input a.1 a.2
def joinCode (j : Join n) : Word := pairBits (RationalMatrix.encode (fun a b => (j.1 a b : ℚ)),
  pairBits (maskCode j.2.1, pairBits (j.2.2.1.val.bits, j.2.2.2.val.bits)))

noncomputable def zero : Word → Word := BinaryTerminalCutMachine.emptyMask
noncomputable def zero_computes : PolyComputes zero := BinaryTerminalCutMachine.emptyMask_computes

theorem zero_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    zero (argCode (c,U)) = maskCode (∅ : Finset (Fin n)) :=
  BinaryTerminalCutMachine.emptyMask_input c U

def argument : Word → Word := discardPrefix
def matrix : Word → Word := extractPrefix ∘ argument
def terminals : Word → Word := discardPrefix ∘ argument
noncomputable def argument_computes : PolyComputes argument := discardPrefix_computes
noncomputable def matrix_computes : PolyComputes matrix := argument_computes.comp extractPrefix_computes
noncomputable def terminals_computes : PolyComputes terminals := argument_computes.comp discardPrefix_computes
noncomputable def cut : Word → Word := BinaryTerminalCutMachine.run ∘ argument
noncomputable def cut_computes : PolyComputes cut := argument_computes.comp BinaryTerminalCutMachine.run_computes
noncomputable def complement : Word → Word := BinaryGraphMaskOps.complement ∘ cut
noncomputable def complement_computes : PolyComputes complement := cut_computes.comp BinaryGraphMaskOps.complement_computes
noncomputable def leftPart (x : Word) : Word := BinaryGraphMaskOps.intersection (pairBits (cut x, terminals x))
noncomputable def rightPart (x : Word) : Word := BinaryGraphMaskOps.intersection (pairBits (complement x, terminals x))
noncomputable def leftPart_computes : PolyComputes leftPart :=
  (cut_computes.pair terminals_computes).comp BinaryGraphMaskOps.intersection_computes
noncomputable def rightPart_computes : PolyComputes rightPart :=
  (complement_computes.pair terminals_computes).comp BinaryGraphMaskOps.intersection_computes
noncomputable def leftOutside : Word → Word := BinaryGraphMaskOps.outside ∘ cut
noncomputable def rightOutside : Word → Word := BinaryGraphMaskOps.outside ∘ complement
noncomputable def leftOutside_computes : PolyComputes leftOutside := cut_computes.comp BinaryGraphMaskOps.outside_computes
noncomputable def rightOutside_computes : PolyComputes rightOutside := complement_computes.comp BinaryGraphMaskOps.outside_computes
noncomputable def leftRep : Word → Word := List.tail ∘ leftOutside
noncomputable def rightRep : Word → Word := List.tail ∘ rightOutside
noncomputable def leftRep_computes : PolyComputes leftRep := leftOutside_computes.comp tail_computes
noncomputable def rightRep_computes : PolyComputes rightRep := rightOutside_computes.comp tail_computes

noncomputable def leftCapacity (x : Word) : Word := BinaryCutContraction.run (pairBits (pairBits (cut x, leftRep x), matrix x))
noncomputable def rightCapacity (x : Word) : Word := BinaryCutContraction.run (pairBits (pairBits (complement x, rightRep x), matrix x))
noncomputable def leftCapacity_computes : PolyComputes leftCapacity :=
  ((cut_computes.pair leftRep_computes).pair matrix_computes).comp BinaryCutContraction.run_computes
noncomputable def rightCapacity_computes : PolyComputes rightCapacity :=
  ((complement_computes.pair rightRep_computes).pair matrix_computes).comp BinaryCutContraction.run_computes
noncomputable def leftChild (x : Word) : Word := pairBits (leftCapacity x, leftPart x)
noncomputable def rightChild (x : Word) : Word := pairBits (rightCapacity x, rightPart x)
noncomputable def leftChild_computes : PolyComputes leftChild := leftCapacity_computes.pair leftPart_computes
noncomputable def rightChild_computes : PolyComputes rightChild := rightCapacity_computes.pair rightPart_computes
noncomputable def joinData (x : Word) : Word := pairBits (matrix x, pairBits (cut x, pairBits (leftRep x, rightRep x)))
noncomputable def joinData_computes : PolyComputes joinData :=
  matrix_computes.pair (cut_computes.pair (leftRep_computes.pair rightRep_computes))
noncomputable def forkWord (x : Word) : Word := pairBits ([true], pairBits (joinData x, pairBits (leftChild x, rightChild x)))
noncomputable def forkWord_computes : PolyComputes forkWord :=
  (const_computes [true]).pair (joinData_computes.pair (leftChild_computes.pair rightChild_computes))
noncomputable def leafWord (x : Word) : Word := pairBits ([], cut x)
noncomputable def leafWord_computes : PolyComputes leafWord := (const_computes []).pair cut_computes
noncomputable def emptyWord (x : Word) : Word := pairBits ([], zero (argument x))
noncomputable def emptyWord_computes : PolyComputes emptyWord :=
  (const_computes []).pair (argument_computes.comp zero_computes)

noncomputable def expand (x : Word) : Word :=
  if BinaryGraphMaskOps.odd (leftPart x) then leafWord x else
  if leftOutside x = [] then emptyWord x else
  if rightOutside x = [] then emptyWord x else forkWord x
noncomputable def expand_computes : PolyComputes expand := by
  have h := (leftPart_computes.comp BinaryGraphMaskOps.odd_computes).cond leafWord_computes
    ((leftOutside_computes.comp isEmpty_computes).cond emptyWord_computes
      ((rightOutside_computes.comp isEmpty_computes).cond emptyWord_computes forkWord_computes))
  unfold expand
  simpa only [Function.comp_def, decide_eq_true_eq] using h

@[simp] theorem argument_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    argument (pairBits (ctx, argCode (c,U))) = argCode (c,U) := by simp [argument]
@[simp] theorem matrix_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    matrix (pairBits (ctx, argCode (c,U))) = RationalMatrix.encode (fun i j => (c i j : ℚ)) := by
  simp [matrix, argument, argCode, BinaryTerminalCutMachine.input]
@[simp] theorem terminals_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    terminals (pairBits (ctx, argCode (c,U))) = maskCode U := by
  simp [terminals, argument, argCode, BinaryTerminalCutMachine.input]
@[simp] theorem cut_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    cut (pairBits (ctx, argCode (c,U))) = maskCode (BinaryTerminalMincut.terminalCut c U) := by
  simp only [cut, Function.comp_apply, argument_pair]
  exact BinaryTerminalCutMachine.run_input c U
@[simp] theorem complement_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    complement (pairBits (ctx, argCode (c,U))) = maskCode ((BinaryTerminalMincut.terminalCut c U)ᶜ) := by
  rw [complement, Function.comp_apply, cut_pair, BinaryGraphMaskOps.complement_input]
@[simp] theorem leftPart_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    leftPart (pairBits (ctx, argCode (c,U))) = maskCode (BinaryTerminalMincut.terminalCut c U ∩ U) := by
  rw [leftPart, cut_pair, terminals_pair, BinaryGraphMaskOps.intersection_input]
@[simp] theorem rightPart_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    rightPart (pairBits (ctx, argCode (c,U))) = maskCode ((BinaryTerminalMincut.terminalCut c U)ᶜ ∩ U) := by
  rw [rightPart, complement_pair, terminals_pair, BinaryGraphMaskOps.intersection_input]
@[simp] theorem leftOutside_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    leftOutside (pairBits (ctx, argCode (c,U))) = Find.optionEncode
      ((BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U)).map (fun v => v.val.bits)) := by
  rw [leftOutside, Function.comp_apply, cut_pair, BinaryGraphMaskOps.outside_input]
@[simp] theorem rightOutside_pair (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    rightOutside (pairBits (ctx, argCode (c,U))) = Find.optionEncode
      ((BinaryOddMincut.outside ((BinaryTerminalMincut.terminalCut c U)ᶜ)).map (fun v => v.val.bits)) := by
  rw [rightOutside, Function.comp_apply, complement_pair, BinaryGraphMaskOps.outside_input]

theorem expand_input (ctx : Word) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    expand (pairBits (ctx, argCode (c,U))) =
      BinaryRecursiveMachine.branchCode argCode maskCode joinCode (BinaryOddRecursion.expand (c,U)) := by
  unfold expand BinaryOddRecursion.expand
  simp only [leftPart_pair, BinaryGraphMaskOps.odd_input, OddSide, decide_eq_true_eq]
  by_cases ho : Odd ((BinaryTerminalMincut.terminalCut c U) ∩ U).card
  · simp only [ho, ite_true, leafWord, cut_pair, BinaryRecursiveMachine.branchCode]
  · simp only [ho, ite_false, leftOutside_pair, rightOutside_pair]
    cases hr : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U) <;>
      cases hq : BinaryOddMincut.outside ((BinaryTerminalMincut.terminalCut c U)ᶜ) <;>
      simp only [Option.map_none, Option.map_some, Find.optionEncode, List.cons_ne_nil,
        ite_true, ite_false, emptyWord, argument_pair, zero_input, BinaryRecursiveMachine.branchCode]
    rename_i r q
    simp only [forkWord, joinData, leftChild, rightChild, leftCapacity, rightCapacity,
      leftRep, rightRep, Function.comp_apply, leftOutside_pair, rightOutside_pair,
      hr, hq, Option.map_some, Find.optionEncode, List.tail_cons, cut_pair, complement_pair,
      matrix_pair, leftPart_pair, rightPart_pair]
    have hx := BinaryCutContraction.run_input c (BinaryTerminalMincut.terminalCut c U) r
    have hy := BinaryCutContraction.run_input c ((BinaryTerminalMincut.terminalCut c U)ᶜ) q
    change BinaryCutContraction.run (pairBits (pairBits (maskCode (BinaryTerminalMincut.terminalCut c U), r.val.bits),
      RationalMatrix.encode (fun i j => (c i j : ℚ)))) = _ at hx
    change BinaryCutContraction.run (pairBits (pairBits (maskCode ((BinaryTerminalMincut.terminalCut c U)ᶜ), q.val.bits),
      RationalMatrix.encode (fun i j => (c i j : ℚ)))) = _ at hy
    rw [hx, hy]
    rfl

-- Join input: pair(context, pair(join-data, pair(left-result, right-result))).
def joinWord : Word → Word := extractPrefix ∘ discardPrefix
def joinMatrix : Word → Word := extractPrefix ∘ joinWord
def joinRegion : Word → Word := extractPrefix ∘ discardPrefix ∘ joinWord
def joinLeftRep : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix ∘ joinWord
def joinRightRep : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix ∘ joinWord
def leftResult : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix
def rightResult : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix
noncomputable def joinWord_computes : PolyComputes joinWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def joinMatrix_computes : PolyComputes joinMatrix := joinWord_computes.comp extractPrefix_computes
noncomputable def joinRegion_computes : PolyComputes joinRegion :=
  (joinWord_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def joinLeftRep_computes : PolyComputes joinLeftRep :=
  ((joinWord_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def joinRightRep_computes : PolyComputes joinRightRep :=
  ((joinWord_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def leftResult_computes : PolyComputes leftResult :=
  (discardPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def rightResult_computes : PolyComputes rightResult :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def leftLift (x : Word) : Word := BinaryGraphMaskOps.lift
  (pairBits (joinRegion x, pairBits (joinLeftRep x, leftResult x)))
noncomputable def rightLift (x : Word) : Word := BinaryGraphMaskOps.lift
  (pairBits (BinaryGraphMaskOps.complement (joinRegion x), pairBits (joinRightRep x, rightResult x)))
noncomputable def leftLift_computes : PolyComputes leftLift :=
  (joinRegion_computes.pair (joinLeftRep_computes.pair leftResult_computes)).comp BinaryGraphMaskOps.lift_computes
noncomputable def rightLift_computes : PolyComputes rightLift :=
  ((joinRegion_computes.comp BinaryGraphMaskOps.complement_computes).pair
    (joinRightRep_computes.pair rightResult_computes)).comp BinaryGraphMaskOps.lift_computes
noncomputable def leftCost (x : Word) : Word := BinaryCutCapacity.run (pairBits (leftLift x, joinMatrix x))
noncomputable def rightCost (x : Word) : Word := BinaryCutCapacity.run (pairBits (rightLift x, joinMatrix x))
noncomputable def leftCost_computes : PolyComputes leftCost :=
  (leftLift_computes.pair joinMatrix_computes).comp BinaryCutCapacity.run_computes
noncomputable def rightCost_computes : PolyComputes rightCost :=
  (rightLift_computes.pair joinMatrix_computes).comp BinaryCutCapacity.run_computes
noncomputable def cheaper (x : Word) : Bool :=
  decide (BinaryRational.decode (leftCost x) ≤ BinaryRational.decode (rightCost x))
noncomputable def cheaper_computes : PolyComputes (fun x => [cheaper x]) := by
  have h := ((RatOps.ofWords leftCost_computes).pair (RatOps.ofWords rightCost_computes)).comp BinaryRational.leWords_computes
  simpa only [cheaper, Function.comp_def, BinaryRational.leWords_pair] using h
noncomputable def combine (x : Word) : Word := if cheaper x then leftLift x else rightLift x
noncomputable def combine_computes : PolyComputes combine := cheaper_computes.cond leftLift_computes rightLift_computes

theorem combine_input (ctx : Word) (j : Join n) (X Y : Finset (Fin n)) :
    combine (pairBits (ctx, pairBits (joinCode j, pairBits (maskCode X, maskCode Y)))) =
      maskCode (BinaryOddRecursion.combine j X Y) := by
  rcases j with ⟨c,S,r,q⟩
  simp only [combine, cheaper, leftCost, rightCost, leftLift, rightLift, joinMatrix, joinRegion,
    joinLeftRep, joinRightRep, leftResult, rightResult, joinWord, Function.comp_apply, joinCode,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryGraphMaskOps.complement_input,
    BinaryGraphMaskOps.lift_input]
  have hx := BinaryCutCapacity.run_nat c (lift (contractMap S r) X)
  have hy := BinaryCutCapacity.run_nat c (lift (contractMap Sᶜ q) Y)
  change BinaryCutCapacity.run (pairBits (maskCode (lift (contractMap S r) X),
    RationalMatrix.encode (fun a b => (c a b : ℚ)))) = _ at hx
  change BinaryCutCapacity.run (pairBits (maskCode (lift (contractMap Sᶜ q) Y),
    RationalMatrix.encode (fun a b => (c a b : ℚ)))) = _ at hy
  rw [hx, hy]
  simp only [BinaryRational.decode_encode, Nat.cast_le, decide_eq_true_eq,
    BinaryOddRecursion.combine, BinaryOddMincut.cheaper]
  split_ifs <;> rfl

end UnifiedPSD.BinaryOddCallbacks
