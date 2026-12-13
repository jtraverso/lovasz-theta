import BinaryAllocationStep
import ConcreteAllocationUniformHeight

/-! # Bounded binary iteration of the allocation forward pass

The truncation width is a fixed polynomial in the actual input length.
The semantic contract discharges it using the uniform heights of visited
rational states and the linear number of stored local-choice frames.
-/

namespace UnifiedPSD.BinaryAllocationForward
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool MaterializedAllocationDriver ConstructiveAllocationDP
open ConcreteGraphStateHeight RationalHeightBounds BlockAllocationDP BlockLeafMessages

attribute [local irreducible] WordList.Fold.run BinaryAllocationStep.operation

variable {n : ℕ}

theorem fold_stack_length (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (selector : Selector (Fin n)) (steps : List (Step (Fin n))) (state : ForwardState (Fin n)) :
    (steps.foldl (advance localValue selector) state).stack.length = state.stack.length+steps.length := by
  induction steps generalizing state with
  | nil => simp
  | cons step steps ih =>
    simp only [List.foldl_cons,ih,advance,List.length_cons]
    omega

theorem schedule_parents {A : Finset (Finset (Fin n))} (schedule : Schedule A) :
    ∀ step ∈ scheduleList schedule,step.2 ∈ step.1 := by
  induction schedule with
  | nil => simp [scheduleList]
  | cons B p hB hp hb tail ih =>
    intro step hs
    simp only [scheduleList,List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hp
    · exact ih step hs

theorem fold_input (ctx : Word) (select value : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hs : BinaryAllocationStep.SelectorContract ctx select selector)
    (hv : BinaryAllocationStep.ValueContract ctx value localValue)
    (steps : List (Step (Fin n))) (hsteps : ∀ step ∈ steps,step.2 ∈ step.1)
    (state : ForwardState (Fin n)) :
    (steps.map BinaryAllocationStep.stepCode).foldl
      (Fold.operation (BinaryAllocationStep.operation select value) ctx)
      (BinaryAllocationStep.stateCode state) =
        BinaryAllocationStep.stateCode (steps.foldl (advance localValue selector) state) := by
  induction steps generalizing state with
  | nil => rfl
  | cons step steps ih =>
    obtain ⟨B,p⟩ := step
    simp only [List.map_cons,List.foldl_cons,Fold.operation]
    rw [show pairBits (ctx,pairBits (BinaryAllocationStep.stepCode (B,p),BinaryAllocationStep.stateCode state)) =
      BinaryAllocationStep.input ctx (B,p) state from rfl,
      BinaryAllocationStep.operation_input ctx select value selector localValue hs hv B p
        (hsteps (B,p) (by simp))]
    exact ih (fun step hh => hsteps step (by simp only [List.mem_cons]; exact Or.inr hh)) _

theorem every_prefix {A : Finset (Finset (Fin n))} (schedule : Schedule A)
    (P : (Fin n → ℚ) → (Fin n → ℚ) → Prop)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) (selector : Selector (Fin n))
    (F0 F1 : Fin n → ℚ) (h : EveryState P schedule localValue selector F0 F1) (k : ℕ) :
    P (forward localValue selector ((scheduleList schedule).take k) F0 F1 []).free
      (forward localValue selector ((scheduleList schedule).take k) F0 F1 []).busy := by
  induction schedule generalizing F0 F1 k with
  | nil => simpa only [EveryState,scheduleList,List.take_nil,forward,List.foldl_nil] using h
  | @cons A B p hB hp hb tail ih =>
    cases k with
    | zero => exact h.1
    | succ k =>
      let S0 := selector B p hp false F0 F1
      let S1 := selector B p hp true F0 F1
      let g0 := localScore B p (localValue B) F0 F1 S0
      let g1 := localScore B p (localValue B) F0 F1 S1
      let H0 := updateFree B p F0 F1 g0 g1
      let H1 := updateBusy B p F1 g0
      let frame : Frame (Fin n) := ⟨B,p,S0,S1,decide (F0 p+g0 ≤ F1 p+g1)⟩
      simp only [scheduleList,List.take_succ_cons,forward_cons_of_mem localValue selector B p hp]
      change P (forward localValue selector ((scheduleList tail).take k) H0 H1 [frame]).free
        (forward localValue selector ((scheduleList tail).take k) H0 H1 [frame]).busy
      rw [forward_stack _ _ _ _ _ [frame]]
      exact ih H0 H1 h.2 k

theorem row_length {H : ℕ} (F : Fin n → ℚ) (hF : ∀ v,BitsBound (F v) H) :
    (RationalMatrix.rowEncode F).length ≤ n*(6*H+14) := by
  rw [RationalMatrix.rowEncode_eq]
  have hh := encode_le_bound (List.ofFn (fun v => BinaryRational.encode (F v))) (3*H+6) (by
    intro w hw
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hw
    exact BinaryRational.encode_height (hF v))
  simp only [List.length_ofFn] at hh
  convert hh using 1; ring

theorem frame_length (frame : Frame (Fin n)) :
    (BinaryAllocationReplay.frameCode frame).length ≤ 26*n+5 := by
  rw [BinaryAllocationReplay.frameCode_length]
  have hp := (Indices.bits_length_le frame.parent.val).trans (Nat.le_of_lt frame.parent.isLt)
  omega

theorem state_length {H : ℕ} (state : ForwardState (Fin n))
    (hstate : ∀ v,BitsBound (state.free v) H ∧ BitsBound (state.busy v) H) :
    (BinaryAllocationStep.stateCode state).length ≤
      4*n*(6*H+14)+state.stack.length*(52*n+12)+2 := by
  have h0 := row_length state.free (fun v => (hstate v).1)
  have h1 := row_length state.busy (fun v => (hstate v).2)
  have hs := encode_le_bound (state.stack.map BinaryAllocationReplay.frameCode) (26*n+5) (by
    intro w hw
    obtain ⟨frame,_,rfl⟩ := List.mem_map.mp hw
    exact frame_length frame)
  simp only [List.length_map] at hs
  simp only [BinaryAllocationStep.stateCode,pairBits_length]
  nlinarith

def initial : ForwardState (Fin n) := ⟨fun _ => 0,fun _ => 0,[]⟩
def input (ctx : Word) (steps : List (Step (Fin n))) : Word :=
  Fold.pack (WordList.encode (steps.map BinaryAllocationStep.stepCode)) ctx
    (BinaryAllocationStep.stateCode (initial (n := n)))

theorem input_dimension (ctx : Word) (steps : List (Step (Fin n))) : n ≤ (input ctx steps).length := by
  have hh := length_le_encode (List.ofFn (fun _ : Fin n => BinaryRational.encode 0))
  simp only [List.length_ofFn,← RationalMatrix.rowEncode_eq] at hh
  simp only [input,Fold.length_pack,BinaryAllocationStep.stateCode,pairBits_length,initial]
  omega

theorem input_steps (ctx : Word) (steps : List (Step (Fin n))) : steps.length ≤ (input ctx steps).length := by
  have hh := length_le_encode (steps.map BinaryAllocationStep.stepCode)
  simp only [List.length_map] at hh
  simp only [input,Fold.length_pack]
  omega

noncomputable def storagePoly : Polynomial ℕ := 1000000*(Polynomial.X+1)^6
noncomputable def run (select value : Word → Word) : Word → Word :=
  Fold.run (BinaryAllocationStep.operation select value) storagePoly
noncomputable def run_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (run select value) :=
  Fold.run_computes (BinaryAllocationStep.operation_computes hs hv) storagePoly

theorem run_input {A : Finset (Finset (Fin n))} (schedule : Schedule A)
    (ctx : Word) (select value : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hs : BinaryAllocationStep.SelectorContract ctx select selector)
    (hv : BinaryAllocationStep.ValueContract ctx value localValue)
    (H : ℕ)
    (hstate : EveryState (fun F0 F1 => ∀ v,BitsBound (F0 v) H ∧ BitsBound (F1 v) H)
      schedule localValue selector (fun _ => 0) (fun _ => 0))
    (hH : H ≤ 3000*((input ctx (scheduleList schedule)).length+1)^5) :
    run select value (input ctx (scheduleList schedule)) = BinaryAllocationStep.stateCode
      (forward localValue selector (scheduleList schedule) (fun _ => 0) (fun _ => 0) []) := by
  let steps := scheduleList schedule
  let W := WordList.encode (steps.map BinaryAllocationStep.stepCode)
  let N := (input ctx steps).length
  let B := 4*n*(6*H+14)+steps.length*(52*n+12)+2
  have hprefix (k : ℕ) :
      ((steps.map BinaryAllocationStep.stepCode).take k |>.foldl
        (Fold.operation (BinaryAllocationStep.operation select value) ctx)
          (BinaryAllocationStep.stateCode (initial (n := n)))).length ≤ B := by
    rw [← List.map_take,fold_input ctx select value selector localValue hs hv _
      (fun step hh => schedule_parents schedule step (List.mem_of_mem_take hh))]
    have hb := every_prefix schedule _ localValue selector _ _ hstate k
    have hh := state_length (forward localValue selector (steps.take k) (fun _ => 0) (fun _ => 0) []) hb
    have hlen := fold_stack_length localValue selector (steps.take k) (initial (n := n))
    simp only [initial,List.length_nil,Nat.zero_add] at hlen
    change (forward localValue selector (steps.take k) (fun _ => 0) (fun _ => 0) []).stack.length = _ at hlen
    rw [hlen] at hh
    exact hh.trans (by dsimp only [B]; gcongr; exact List.length_take_le' k steps)
  have hpoly : 2*W.length+2*ctx.length+B+2 ≤ storagePoly.eval N := by
    have hn := input_dimension ctx steps
    have hslen := input_steps ctx steps
    have hparts : 2*W.length+2*ctx.length ≤ N := by
      dsimp only [W,N,input]
      rw [Fold.length_pack]
      omega
    let P := N+1
    have hp : 1 ≤ P := by omega
    have hp16 : P ≤ P^6 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 6 by omega)
    have hp26 : P^2 ≤ P^6 := Nat.pow_le_pow_right hp (by omega)
    have hb : B ≤ 4*P*(6*(3000*P^5)+14)+P*(52*P+12)+2 := by
      dsimp only [B]
      gcongr <;> omega
    have hb' : B ≤ 72000*P^6+52*P^2+68*P+2 := by
      convert hb using 1; ring
    have hNP : N ≤ P := by omega
    have hp06 : 1 ≤ P^6 := one_le_pow₀ hp
    simp only [storagePoly,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ 1000000*P^6
    omega
  unfold run input
  rw [Fold.run_encode (BinaryAllocationStep.operation select value) storagePoly ctx
    (BinaryAllocationStep.stateCode (initial (n := n))) (steps.map BinaryAllocationStep.stepCode) B hprefix hpoly]
  exact fold_input ctx select value selector localValue hs hv steps (schedule_parents schedule) initial

/-- Graph-class instantiation removes the intermediate storage-budget
premise. The input-weight condition is the elementary bound supplied by a
binary rational matrix encoding, not a running-time oracle. -/
theorem run_graph_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : GraphClassAlgorithm.classTest G = true)
    (schedule : Schedule (FiniteBlockDecomposition.blocks G Finset.univ))
    (ctx : Word) (select value : Word → Word)
    (selector : Selector (Fin n)) (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hs : BinaryAllocationStep.SelectorContract ctx select selector)
    (hv : BinaryAllocationStep.ValueContract ctx value localValue)
    (hlocal : ∀ B ∈ FiniteBlockDecomposition.blocks G Finset.univ,∀ S ⊆ B,
      (localValue B S : ℝ) = GraphSelectedValue.selectedValue G (fun e => (w e : ℝ)) S)
    (hselector : SelectorCorrect (FiniteBlockDecomposition.blocks G Finset.univ) localValue selector)
    (hw : ∀ e,BitsBound (w e) (input ctx (scheduleList schedule)).length) :
    run select value (input ctx (scheduleList schedule)) = BinaryAllocationStep.stateCode
      (forward localValue selector (scheduleList schedule) (fun _ => 0) (fun _ => 0) []) := by
  apply run_input schedule ctx select value selector localValue hs hv
    (ConcreteGraphMessageHeight.messageBits (Fintype.card G.edgeSet) (input ctx (scheduleList schedule)).length)
  · exact ConcreteAllocationUniformHeight.everyState_bits G w hG localValue hlocal
      schedule selector hselector _ hw
  · exact ConcreteAllocationUniformHeight.messageBits_polynomial G _
      (input_dimension ctx (scheduleList schedule))

end UnifiedPSD.BinaryAllocationForward
