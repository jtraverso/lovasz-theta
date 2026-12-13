import MaterializedAllocationDriver

/-! # Exact block coverage of the computed allocation table -/

namespace UnifiedPSD.MaterializedAllocationTable
open scoped BigOperators
open MaterializedAllocationDriver ConstructiveAllocationDP BlockAllocationDP BlockAllocationStates

variable {V : Type*} [DecidableEq V]

theorem forward_keys (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (steps : List (Step V)) (state : ForwardState V) :
    ((steps.foldl (advance localValue select) state).stack.map Frame.block) =
      (steps.map Prod.fst).reverse ++ state.stack.map Frame.block := by
  induction steps generalizing state with
  | nil => simp
  | cons step steps ih =>
    rw [List.foldl_cons,ih]
    simp only [advance,List.map_cons,List.reverse_cons,List.singleton_append,List.append_assoc]

theorem replay_keys (stack : List (Frame V)) (state : ReplayState V) :
    ((stack.foldl restore state).table.map Prod.fst) =
      (stack.map Frame.block).reverse ++ state.table.map Prod.fst := by
  induction stack generalizing state with
  | nil => simp
  | cons frame stack ih =>
    rw [List.foldl_cons,ih]
    simp only [restore,List.map_cons,List.reverse_cons,List.singleton_append,List.append_assoc]

variable [Fintype V]

theorem output_keys (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (steps : List (Step V)) (F0 F1 : V → ℚ) :
    ((output localValue select steps F0 F1).2.table.map Prod.fst) = steps.map Prod.fst := by
  simp only [output,replay,replay_keys,List.map_nil,List.append_nil,forward,forward_keys,
    List.reverse_reverse]

omit [Fintype V] in
theorem schedule_keys {A : Finset (Finset V)} (schedule : Schedule A) :
    ((scheduleList schedule).map Prod.fst).Nodup ∧
      ((scheduleList schedule).map Prod.fst).toFinset = A := by
  induction schedule with
  | nil => simp [scheduleList]
  | @cons A B p hB hp hb tail ih =>
    have hn : B ∉ (scheduleList tail).map Prod.fst := by
      rw [← List.mem_toFinset,ih.2]
      exact Finset.notMem_erase _ _
    simp only [scheduleList,List.map_cons,List.nodup_cons,List.toFinset_cons]
    exact ⟨⟨hn,ih.1⟩,by rw [ih.2,Finset.insert_erase hB]⟩

theorem output_keys_nodup {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V) (F0 F1 : V → ℚ) :
    ((output localValue select (scheduleList schedule) F0 F1).2.table.map Prod.fst).Nodup ∧
      ((output localValue select (scheduleList schedule) F0 F1).2.table.map Prod.fst).toFinset = A := by
  rw [output_keys]
  exact schedule_keys schedule

omit [Fintype V] in
theorem sum_lookup (table : List (Finset V × Finset V))
    (hn : (table.map Prod.fst).Nodup) (f : Finset V → Finset V → ℚ) :
    (table.map (fun entry => f entry.1 entry.2)).sum =
      ∑ B ∈ (table.map Prod.fst).toFinset,f B (lookup table B) := by
  induction table with
  | nil => simp
  | cons entry table ih =>
    obtain ⟨B,S⟩ := entry
    simp only [List.map_cons,List.nodup_cons] at hn
    rw [List.map_cons,List.sum_cons,ih hn.2,List.map_cons,List.toFinset_cons,
      Finset.sum_insert (by simpa only [List.mem_toFinset] using hn.1)]
    simp only [lookup,ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    have hCB : C ≠ B := by
      intro he
      subst C
      exact hn.1 (List.mem_toFinset.mp hC)
    simp only [hCB,ite_false]

end UnifiedPSD.MaterializedAllocationTable
