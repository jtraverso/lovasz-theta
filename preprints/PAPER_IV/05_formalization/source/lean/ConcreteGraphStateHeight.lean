import ConcreteGraphMessageHeight

/-! # All visited states and all modified matching inputs have bounded height

Every nonzero vertex message present at any recursive call is one of the
messages recorded earlier in the complete constructive trace. This removes
the message-membership premises when bounding actual matching inputs.
-/

namespace UnifiedPSD.ConcreteGraphStateHeight
open ConstructiveAllocationDP ConstructiveAllocationTrace BlockAllocationDP
open BlockLeafMessages ConcreteGraphOptimizer GraphClassAlgorithm
open ConcreteGraphMessageHeight RationalHeightBounds

section States
variable {V : Type*} [Fintype V] [DecidableEq V]

def EveryState (P : (V → ℚ) → (V → ℚ) → Prop) :
    {A : Finset (Finset V)} → Schedule A →
    (Finset V → Finset V → ℚ) → Selector V → (V → ℚ) → (V → ℚ) → Prop
  | _,.nil,_,_,F0,F1 => P F0 F1
  | _,.cons B p _ hp _ tail,localValue,select,F0,F1 =>
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    P F0 F1 ∧ EveryState P tail localValue select
      (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)

omit [Fintype V] in
theorem EveryState.mono {P Q : (V → ℚ) → (V → ℚ) → Prop}
    {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (F0 F1 : V → ℚ) (h : EveryState P schedule localValue select F0 F1)
    (hPQ : ∀ F0 F1,P F0 F1 → Q F0 F1) :
    EveryState Q schedule localValue select F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil => exact hPQ F0 F1 h
  | cons B p hB hp hb tail ih =>
    exact ⟨hPQ F0 F1 h.1,ih _ _ h.2⟩

theorem everyState_in {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (F0 F1 : V → ℚ) (K : Set ℚ) (hz : 0 ∈ K)
    (hstate : ∀ v,F0 v ∈ K ∧ F1 v ∈ K)
    (htrace : ∀ q ∈ ConstructiveAllocationTrace.trace schedule localValue select F0 F1,q ∈ K) :
    EveryState (fun H0 H1 => ∀ v,H0 v ∈ K ∧ H1 v ∈ K)
      schedule localValue select F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil => exact hstate
  | cons B p hB hp hb tail ih =>
    let g0 := localScore B p (localValue B) F0 F1 (select B p hp false F0 F1)
    let g1 := localScore B p (localValue B) F0 F1 (select B p hp true F0 F1)
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    have h0p : H0 p ∈ K := htrace _ (by
      change H0 p ∈ g0 :: g1 :: H0 p :: H1 p :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h1p : H1 p ∈ K := htrace _ (by
      change H1 p ∈ g0 :: g1 :: H0 p :: H1 p :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hnew : ∀ v,H0 v ∈ K ∧ H1 v ∈ K := by
      intro v
      by_cases hvp : v = p
      · subst v
        exact ⟨h0p,h1p⟩
      · by_cases hvB : v ∈ B
        · simpa only [H0,H1,updateFree,updateBusy,ite_eq_right hvp,ite_eq_left hvB] using
            (show (0 : ℚ) ∈ K ∧ (0 : ℚ) ∈ K from ⟨hz,hz⟩)
        · simpa only [H0,H1,updateFree,updateBusy,ite_eq_right hvp,ite_eq_right hvB] using hstate v
    have htail : ∀ q ∈ ConstructiveAllocationTrace.trace tail localValue select H0 H1,q ∈ K := by
      intro q hq
      apply htrace q
      change q ∈ g0 :: g1 :: H0 p :: H1 p :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
    exact ⟨hstate,ih H0 H1 hnew htail⟩
end States

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem actual_states_messages (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    EveryState (fun F0 F1 => ∀ v,MessageOrZero G w hG (F0 v) ∧ MessageOrZero G w hG (F1 v))
      (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
      (localValue G w hG) (ComputedGraphRecovery.select G w hG (localValue G w hG))
      (fun _ => 0) (fun _ => 0) := by
  apply everyState_in _ _ _ _ _ {q | MessageOrZero G w hG q}
  · exact Or.inl rfl
  · intro v
    exact ⟨Or.inl rfl,Or.inl rfl⟩
  · intro q hq
    exact Or.inr hq

/-- This bound applies to every sorted-pair input at every actual recursive
state, and therefore to each modified edge queried by a matching selector. -/
theorem all_modified_inputs_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    EveryState (fun F0 F1 => ∀ e : OAI.BinaryMatching.Pair n,
      BitsBound (SortedGraphMatching.sortedWeight G w (fun v => F1 v-F0 v) e)
        (messageBits (Fintype.card G.edgeSet) L+2))
      (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
      (localValue G w hG) (ComputedGraphRecovery.select G w hG (localValue G w hG))
      (fun _ => 0) (fun _ => 0) := by
  apply EveryState.mono _ _ _ _ _ (actual_states_messages G w hG)
  intro F0 F1 hstate e
  unfold SortedGraphMatching.sortedWeight
  split_ifs with he
  · exact modified_weight_bits G w hG L hw (SortedGraphMatching.edgeAt G e he)
      (F0 e.val.1) (F1 e.val.1) (F0 e.val.2) (F1 e.val.2)
      (hstate e.val.1).1 (hstate e.val.1).2 (hstate e.val.2).1 (hstate e.val.2).2
  · exact bits_zero.mono (Nat.zero_le _)

end UnifiedPSD.ConcreteGraphStateHeight
