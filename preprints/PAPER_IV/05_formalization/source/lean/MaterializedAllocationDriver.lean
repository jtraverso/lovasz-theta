import ConstructiveAllocationDP
import ListBlockSchedule

/-! # A two-pass allocation driver with explicit tables

The forward pass keeps two rational vertex arrays and a stack of local
choices. The reverse pass keeps a list of block assignments and a vertex
mask. No real matrix or implicit selection function is evaluated by either
pass. The table lookup used in the correctness theorem is only an interface
to the pre-existing allocation specification.
-/

open scoped BigOperators

namespace UnifiedPSD.MaterializedAllocationDriver
open ConstructiveAllocationDP BlockAllocationDP BlockAllocationStates BlockLeafMessages

variable {V : Type*} [DecidableEq V]

abbrev Step (V : Type*) := Finset V × V

structure Frame (V : Type*) where
  block : Finset V
  parent : V
  zeroSet : Finset V
  oneSet : Finset V
  preferOne : Bool

structure ForwardState (V : Type*) where
  free : V → ℚ
  busy : V → ℚ
  stack : List (Frame V)

structure ReplayState (V : Type*) where
  table : List (Finset V × Finset V)
  used : Finset V

def lookup : List (Finset V × Finset V) → Selection V
  | [],_ => ∅
  | (B,S)::tail,C => if C = B then S else lookup tail C

theorem lookup_cons (B S : Finset V) (xs : List (Finset V × Finset V)) :
    lookup ((B,S)::xs) = BlockAllocationStates.insert (lookup xs) B S := by
  funext C
  by_cases h : C = B <;> simp [lookup,BlockAllocationStates.insert,h]

def totalSelect (select : Selector V) (B : Finset V) (p : V) (t : Bool)
    (F0 F1 : V → ℚ) : Finset V :=
  if hp : p ∈ B then select B p hp t F0 F1 else ∅

theorem totalSelect_of_mem (select : Selector V) (B : Finset V) (p : V) (hp : p ∈ B)
    (t : Bool) (F0 F1 : V → ℚ) :
    totalSelect select B p t F0 F1 = select B p hp t F0 F1 := by
  simp only [totalSelect,dite_eq_left hp]

def advance (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (state : ForwardState V) (step : Step V) : ForwardState V :=
  let B := step.1
  let p := step.2
  let S0 := totalSelect select B p false state.free state.busy
  let S1 := totalSelect select B p true state.free state.busy
  let g0 := localScore B p (localValue B) state.free state.busy S0
  let g1 := localScore B p (localValue B) state.free state.busy S1
  { free := updateFree B p state.free state.busy g0 g1
    busy := updateBusy B p state.busy g0
    stack := ⟨B,p,S0,S1,decide (state.free p+g0 ≤ state.busy p+g1)⟩::state.stack }

def forward (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (steps : List (Step V)) (F0 F1 : V → ℚ) (stack : List (Frame V)) : ForwardState V :=
  steps.foldl (advance localValue select) ⟨F0,F1,stack⟩

theorem forward_cons_of_mem (localValue : Finset V → Finset V → ℚ)
    (select : Selector V) (B : Finset V) (p : V) (hp : p ∈ B)
    (steps : List (Step V)) (F0 F1 : V → ℚ) (stack : List (Frame V)) :
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    forward localValue select ((B,p)::steps) F0 F1 stack =
      forward localValue select steps (updateFree B p F0 F1 g0 g1)
        (updateBusy B p F1 g0) (⟨B,p,S0,S1,decide (F0 p+g0 ≤ F1 p+g1)⟩::stack) := by
  simp only [forward,List.foldl_cons,advance,totalSelect_of_mem select B p hp]

def chosen (frame : Frame V) (used : Finset V) : Finset V :=
  if frame.parent ∈ used then frame.zeroSet else
    if frame.preferOne then frame.oneSet else frame.zeroSet

def restore (state : ReplayState V) (frame : Frame V) : ReplayState V :=
  let S := chosen frame state.used
  ⟨(frame.block,S)::state.table,S ∪ state.used⟩

def replay (stack : List (Frame V)) : ReplayState V :=
  stack.foldl restore ⟨[],∅⟩

theorem replay_snoc (stack : List (Frame V)) (frame : Frame V) :
    replay (stack++[frame]) = restore (replay stack) frame := by
  simp only [replay,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem forward_stack (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (steps : List (Step V)) (F0 F1 : V → ℚ) (stack : List (Frame V)) :
    forward localValue select steps F0 F1 stack =
      { forward localValue select steps F0 F1 [] with
        stack := (forward localValue select steps F0 F1 []).stack ++ stack } := by
  induction steps generalizing F0 F1 stack with
  | nil => rfl
  | cons step steps ih =>
    let first := advance localValue select (⟨F0,F1,[]⟩ : ForwardState V) step
    change forward localValue select steps first.free first.busy (first.stack++stack) =
      { forward localValue select steps first.free first.busy first.stack with
        stack := (forward localValue select steps first.free first.busy first.stack).stack ++ stack }
    rw [ih _ _ (first.stack++stack),ih _ _ first.stack]
    simp only [List.append_assoc]

variable [Fintype V]

def output (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (steps : List (Step V)) (F0 F1 : V → ℚ) : ℚ × ReplayState V :=
  let state := forward localValue select steps F0 F1 []
  (∑ v,state.free v,replay state.stack)

def scheduleList : {A : Finset (Finset V)} → Schedule A → List (Step V)
  | _,.nil => []
  | _,.cons B p _ _ _ tail => (B,p)::scheduleList tail

/-- This is an equality of executed algorithms, without any local-optimality
assumption. Correct selectors are needed only by the existing specification's
optimality theorem, which can be transported through this equality. -/
theorem output_eq_runRecover {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V) (F0 F1 : V → ℚ) :
    let result := output localValue select (scheduleList schedule) F0 F1
    (result.1,lookup result.2.table) = runRecover schedule localValue select F0 F1 ∧
      ∀ v,v ∈ result.2.used ↔ Used A (lookup result.2.table) v := by
  induction schedule generalizing F0 F1 with
  | nil =>
    refine ⟨rfl,?_⟩
    intro v
    simp [output,scheduleList,forward,replay,Used]
  | @cons A B p hB hp hb tail ih =>
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    let frame : Frame V := ⟨B,p,S0,S1,decide (F0 p+g0 ≤ F1 p+g1)⟩
    let rest := output localValue select (scheduleList tail) H0 H1
    have hi := ih H0 H1
    change (rest.1,lookup rest.2.table) = runRecover tail localValue select H0 H1 ∧
      (∀ v,v ∈ rest.2.used ↔ Used (A.erase B) (lookup rest.2.table) v) at hi
    have hout : output localValue select (scheduleList (.cons B p hB hp hb tail)) F0 F1 =
        (rest.1,restore rest.2 frame) := by
      unfold output
      simp only [scheduleList,forward_cons_of_mem localValue select B p hp]
      change (∑ v,(forward localValue select (scheduleList tail) H0 H1 [frame]).free v,
          replay (forward localValue select (scheduleList tail) H0 H1 [frame]).stack) = _
      rw [forward_stack _ _ _ _ _ [frame],replay_snoc]
      rfl
    have hchoice : chosen frame rest.2.used =
        if Used (A.erase B) (lookup rest.2.table) p then S0
        else if F0 p+g0 ≤ F1 p+g1 then S1 else S0 := by
      simp only [chosen,frame,hi.2 p,decide_eq_true_eq]
    have hselection : lookup (restore rest.2 frame).table =
        recoverLeaf A B p (lookup rest.2.table) S0 S1 F0 F1 g0 g1 := by
      change lookup ((B,chosen frame rest.2.used)::rest.2.table) = _
      rw [lookup_cons,hchoice]
      rfl
    rw [hout]
    refine ⟨?_,?_⟩
    · rw [hselection]
      change (rest.1,recoverLeaf A B p (lookup rest.2.table) S0 S1 F0 F1 g0 g1) =
        ((runRecover tail localValue select H0 H1).1,
          recoverLeaf A B p (runRecover tail localValue select H0 H1).2 S0 S1 F0 F1 g0 g1)
      rw [← hi.1]
    · intro v
      change v ∈ chosen frame rest.2.used ∪ rest.2.used ↔ _
      rw [Finset.mem_union,hi.2 v]
      change _ ↔ Used A (lookup ((B,chosen frame rest.2.used)::rest.2.table)) v
      rw [lookup_cons,used_insert hB]

theorem output_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (hselect : SelectorCorrect A localValue select) :
    let result := output localValue select (scheduleList schedule) (fun _ => 0) (fun _ => 0)
    Feasible A (lookup result.2.table) ∧
      (∑ B ∈ A,localValue B (lookup result.2.table B)) = result.1 ∧
      ∀ s : Selection V,Feasible A s → (∑ B ∈ A,localValue B (s B)) ≤ result.1 := by
  have he := (output_eq_runRecover schedule localValue select (fun _ => 0) (fun _ => 0)).1
  have hc := runRecover_zero_correct schedule localValue select hselect
  rw [← he] at hc
  exact ⟨hc.1,hc.2.1,hc.2.2.2⟩

theorem scheduleList_fin {n : ℕ} {A : Finset (Finset (Fin n))} (schedule : Schedule A) :
    scheduleList schedule = ListBlockSchedule.scheduleList schedule := by
  induction schedule with
  | nil => rfl
  | cons B p hB hp hb tail ih => simp only [scheduleList,ListBlockSchedule.scheduleList,ih]

end UnifiedPSD.MaterializedAllocationDriver
