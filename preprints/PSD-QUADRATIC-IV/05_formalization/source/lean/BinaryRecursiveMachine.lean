import BinaryRecursiveInvariant
import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # A binary machine for the generic recursive command stack

The machine keeps both command and value stacks materialized. Its callbacks
are verified word machines; the semantic theorem links each concrete step to
the imported-and-isolated generic recursion semantics. No tree is enumerated
or supplied as an input certificate.
-/

namespace UnifiedPSD.BinaryRecursiveMachine

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryRecursiveEval

abbrev Word := List Bool

variable {A B C : Type}

def commandCode (ea : A → Word) (ec : C → Word) : Command A C → Word
  | .call k a => pairBits ([], pairBits (List.replicate k true, ea a))
  | .join c => pairBits ([true], ec c)
def branchCode (ea : A → Word) (eb : B → Word) (ec : C → Word) : Branch A B C → Word
  | .leaf b => pairBits ([], eb b)
  | .fork c a b => pairBits ([true], pairBits (ec c, pairBits (ea a, ea b)))
def stateCode (ea : A → Word) (eb : B → Word) (ec : C → Word) (s : State A B C) : Word :=
  pairBits (WordList.encode (s.1.map (commandCode ea ec)), WordList.encode (s.2.map eb))
def pack (ea : A → Word) (eb : B → Word) (ec : C → Word) (ctx : Word) (s : State A B C) : Word :=
  pairBits (ctx, stateCode ea eb ec s)

def context : Word → Word := extractPrefix
def stored : Word → Word := discardPrefix
def tasks : Word → Word := extractPrefix ∘ stored
def values : Word → Word := discardPrefix ∘ stored
def current : Word → Word := WordList.head ∘ tasks
def restTasks : Word → Word := WordList.tail ∘ tasks
def tag : Word → Word := extractPrefix ∘ current
def payload : Word → Word := discardPrefix ∘ current
def fuel : Word → Word := extractPrefix ∘ payload
def argument : Word → Word := discardPrefix ∘ payload
def restValues : Word → Word := WordList.tail ∘ values
noncomputable def context_computes : PolyComputes context := extractPrefix_computes
noncomputable def stored_computes : PolyComputes stored := discardPrefix_computes
noncomputable def tasks_computes : PolyComputes tasks := stored_computes.comp extractPrefix_computes
noncomputable def values_computes : PolyComputes values := stored_computes.comp discardPrefix_computes
noncomputable def current_computes : PolyComputes current := tasks_computes.comp WordList.head_computes
noncomputable def restTasks_computes : PolyComputes restTasks := tasks_computes.comp WordList.tail_computes
noncomputable def tag_computes : PolyComputes tag := current_computes.comp extractPrefix_computes
noncomputable def payload_computes : PolyComputes payload := current_computes.comp discardPrefix_computes
noncomputable def fuel_computes : PolyComputes fuel := payload_computes.comp extractPrefix_computes
noncomputable def argument_computes : PolyComputes argument := payload_computes.comp discardPrefix_computes
noncomputable def restValues_computes : PolyComputes restValues := values_computes.comp WordList.tail_computes

def expanded (ex : Word → Word) (x : Word) : Word := ex (pairBits (context x, argument x))
noncomputable def expanded_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (expanded ex) := (context_computes.pair argument_computes).comp he

def zeroState (zero : Word → Word) (x : Word) : Word :=
  pairBits (restTasks x, WordList.cons (zero (context x)) (values x))
noncomputable def zeroState_computes {zero : Word → Word} (hz : PolyComputes zero) :
    PolyComputes (zeroState zero) :=
  restTasks_computes.pair (WordList.cons_computes (context_computes.comp hz) values_computes)

def leafState (ex : Word → Word) (x : Word) : Word :=
  pairBits (restTasks x, WordList.cons (discardPrefix (expanded ex x)) (values x))
noncomputable def leafState_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (leafState ex) := restTasks_computes.pair
      (WordList.cons_computes ((expanded_computes he).comp discardPrefix_computes) values_computes)

def branchPayload (ex : Word → Word) : Word → Word := discardPrefix ∘ expanded ex
def joinData (ex : Word → Word) : Word → Word := extractPrefix ∘ branchPayload ex
def leftData (ex : Word → Word) : Word → Word := extractPrefix ∘ discardPrefix ∘ branchPayload ex
def rightData (ex : Word → Word) : Word → Word := discardPrefix ∘ discardPrefix ∘ branchPayload ex
noncomputable def branchPayload_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (branchPayload ex) := (expanded_computes he).comp discardPrefix_computes
noncomputable def joinData_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (joinData ex) := (branchPayload_computes he).comp extractPrefix_computes
noncomputable def leftData_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (leftData ex) := ((branchPayload_computes he).comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def rightData_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (rightData ex) := ((branchPayload_computes he).comp discardPrefix_computes).comp discardPrefix_computes

def childCall (data : Word → Word) (x : Word) : Word :=
  pairBits ([], pairBits ((fuel x).tail, data x))
noncomputable def childCall_computes {data : Word → Word} (hd : PolyComputes data) :
    PolyComputes (childCall data) :=
  (const_computes []).pair ((fuel_computes.comp tail_computes).pair hd)

def forkState (ex : Word → Word) (x : Word) : Word :=
  pairBits (WordList.cons (childCall (leftData ex) x)
    (WordList.cons (childCall (rightData ex) x)
      (WordList.cons (pairBits ([true], joinData ex x)) (restTasks x))), values x)
noncomputable def forkState_computes {ex : Word → Word} (he : PolyComputes ex) :
    PolyComputes (forkState ex) :=
  (WordList.cons_computes (childCall_computes (leftData_computes he))
    (WordList.cons_computes (childCall_computes (rightData_computes he))
      (WordList.cons_computes ((const_computes [true]).pair (joinData_computes he)) restTasks_computes))).pair
        values_computes

def callState (zero ex : Word → Word) (x : Word) : Word :=
  if fuel x = [] then zeroState zero x
  else if extractPrefix (expanded ex x) = [] then leafState ex x else forkState ex x
noncomputable def callState_computes {zero ex : Word → Word} (hz : PolyComputes zero) (he : PolyComputes ex) :
    PolyComputes (callState zero ex) := by
  have h := (fuel_computes.comp isEmpty_computes).cond (zeroState_computes hz)
    (((expanded_computes he).comp extractPrefix_computes).comp isEmpty_computes |>.cond
      (leafState_computes he) (forkState_computes he))
  unfold callState
  simpa only [Function.comp_def, decide_eq_true_eq] using h

def combineInput (x : Word) : Word := pairBits (context x,
  pairBits (payload x, pairBits (WordList.head (restValues x), WordList.head (values x))))
noncomputable def combineInput_computes : PolyComputes combineInput := context_computes.pair
  (payload_computes.pair ((restValues_computes.comp WordList.head_computes).pair
    (values_computes.comp WordList.head_computes)))

def joinedState (co : Word → Word) (x : Word) : Word := pairBits (restTasks x,
  WordList.cons (co (combineInput x)) (WordList.tail (restValues x)))
noncomputable def joinedState_computes {co : Word → Word} (hc : PolyComputes co) :
    PolyComputes (joinedState co) := restTasks_computes.pair
      (WordList.cons_computes (combineInput_computes.comp hc)
        (restValues_computes.comp WordList.tail_computes))

def invalidState (x : Word) : Word := pairBits ([], values x)
noncomputable def invalidState_computes : PolyComputes invalidState := (const_computes []).pair values_computes

def joinState (co : Word → Word) (x : Word) : Word :=
  if values x = [] then invalidState x else
  if restValues x = [] then invalidState x else joinedState co x
noncomputable def joinState_computes {co : Word → Word} (hc : PolyComputes co) :
    PolyComputes (joinState co) := by
  have h := (values_computes.comp isEmpty_computes).cond invalidState_computes
    ((restValues_computes.comp isEmpty_computes).cond invalidState_computes (joinedState_computes hc))
  unfold joinState
  simpa only [Function.comp_def, decide_eq_true_eq] using h

def stepState (zero ex co : Word → Word) (x : Word) : Word :=
  if tasks x = [] then stored x else
  if tag x = [] then callState zero ex x else joinState co x
noncomputable def stepState_computes {zero ex co : Word → Word}
    (hz : PolyComputes zero) (he : PolyComputes ex) (hc : PolyComputes co) :
    PolyComputes (stepState zero ex co) := by
  have h := (tasks_computes.comp isEmpty_computes).cond stored_computes
    ((tag_computes.comp isEmpty_computes).cond (callState_computes hz he) (joinState_computes hc))
  unfold stepState
  simpa only [Function.comp_def, decide_eq_true_eq] using h

def runStep (zero ex co : Word → Word) (x : Word) : Word := pairBits (context x, stepState zero ex co x)
noncomputable def runStep_computes {zero ex co : Word → Word}
    (hz : PolyComputes zero) (he : PolyComputes ex) (hc : PolyComputes co) :
    PolyComputes (runStep zero ex co) := context_computes.pair (stepState_computes hz he hc)

private theorem cons_ne_nil (a b : Word) : WordList.cons a b ≠ [] := by
  simp [WordList.cons]
attribute [local simp] cons_ne_nil

theorem runStep_pack (ea : A → Word) (eb : B → Word) (ec : C → Word) (ctx : Word)
    (zero : B) (expand : A → Branch A B C) (combine : C → B → B → B)
    (zm ex co : Word → Word) (hz : zm ctx = eb zero)
    (he : ∀ a, ex (pairBits (ctx, ea a)) = branchCode ea eb ec (expand a))
    (hc : ∀ c x y, co (pairBits (ctx, pairBits (ec c, pairBits (eb x, eb y)))) = eb (combine c x y))
    (s : State A B C) :
    runStep zm ex co (pack ea eb ec ctx s) =
      pack ea eb ec ctx (BinaryRecursiveEval.step zero expand combine s) := by
  rcases s with ⟨w, v⟩
  cases w with
  | nil => simp [runStep, stepState, tasks, stored, context, pack, stateCode, WordList.encode, BinaryRecursiveEval.step]
  | cons cmd w =>
      cases cmd with
      | call k a =>
          cases k with
          | zero =>
              simp [runStep, stepState, callState, zeroState, tasks, stored, context, tag,
                current, payload, fuel, restTasks, values, pack, stateCode, commandCode,
                WordList.encode, hz, BinaryRecursiveEval.step]
          | succ k =>
              cases hex : expand a <;>
                simp [runStep, stepState, callState, leafState, forkState, childCall,
                  leftData, rightData, joinData, branchPayload, expanded, tasks, stored, context,
                  tag, current, payload, fuel, argument, restTasks, values, pack, stateCode,
                  commandCode, branchCode, WordList.encode, List.replicate_succ, he, hex,
                  BinaryRecursiveEval.step]
      | join c =>
          cases v with
          | nil =>
              simp [runStep, stepState, joinState, invalidState, tasks, stored, context, tag,
                current, values, pack, stateCode, commandCode, WordList.encode, BinaryRecursiveEval.step]
          | cons y v =>
              cases v <;>
                simp [runStep, stepState, joinState, invalidState, joinedState, combineInput,
                  tasks, stored, context, tag, current, payload, restTasks, values, restValues,
                  pack, stateCode, commandCode, WordList.encode, hc, BinaryRecursiveEval.step]

end UnifiedPSD.BinaryRecursiveMachine
