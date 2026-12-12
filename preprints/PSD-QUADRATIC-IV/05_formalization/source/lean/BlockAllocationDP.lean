import BlockLeafMessages

/-!
# A finite exact dynamic program derived from the actual block family

The schedule is produced by the separator decomposition. Each step evaluates
the two local parent states, updates the messages at the sole attachment,
and removes the private vertices. The correctness theorem includes an
attaining selected-set configuration for backtracking.
-/

open scoped BigOperators

namespace UnifiedPSD.BlockAllocationDP

open FiniteBlockDecomposition BlockLeafElimination BlockAllocationStates
open BlockLeafMessages AllocationMessages

variable {V : Type*} [Fintype V] [DecidableEq V]

inductive Schedule : Finset (Finset V) → Type _
  | nil : Schedule ∅
  | cons {A} (B : Finset V) (p : V) (hB : B ∈ A) (hp : p ∈ B)
      (hboundary : boundary A B ∅ ⊆ {p}) (tail : Schedule (A.erase B)) : Schedule A

def Schedule.length : {A : Finset (Finset V)} → Schedule A → ℕ
  | _,.nil => 0
  | _,.cons _ _ _ _ _ tail => tail.length + 1

omit [Fintype V] in
theorem Schedule.length_eq_card {A : Finset (Finset V)} (s : Schedule A) : s.length = A.card := by
  induction s with
  | nil => simp [Schedule.length]
  | cons B p hB hp hb tail ih =>
    rw [Schedule.length,ih,Finset.card_erase_of_mem hB]
    have hh := Finset.card_pos.mpr ⟨B,hB⟩
    omega

omit [Fintype V] in
theorem exists_parent {A : Finset (Finset V)} {B : Finset V} (hB : B.Nonempty)
    (hb : (boundary A B ∅).card ≤ 1) : ∃ p ∈ B,boundary A B ∅ ⊆ {p} := by
  classical
  rcases (boundary A B ∅).eq_empty_or_nonempty with he | hn
  · obtain ⟨p,hp⟩ := hB
    exact ⟨p,hp,by simp [he]⟩
  · obtain ⟨p,hp⟩ := hn
    refine ⟨p,(Finset.mem_inter.mp hp).1,?_⟩
    intro v hv
    exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hb) v hv p hp)

omit [Fintype V] in
/-- No rooted incidence tree is assumed: the actual block separator
decomposition supplies a linear-length elimination schedule. -/
theorem exists_schedule {G : SimpleGraph V} {S : Finset V}
    (A : Finset (Finset V)) (hA : A ⊆ blocks G S) : Nonempty (Schedule A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he | hn
    · subst A; exact ⟨.nil⟩
    · obtain ⟨B,hB,hboundary⟩ := blocks_have_leaf A hA hn ∅ (by simp)
      have hsize := (mem_blocks_iff.mp (hA hB)).2.1
      obtain ⟨p,hp,hpbound⟩ := exists_parent (Finset.card_pos.mp (by omega)) hboundary
      obtain ⟨tail⟩ := ih (A.erase B) (Finset.erase_ssubset hB)
        ((Finset.erase_subset _ _).trans hA)
      exact ⟨.cons B p hB hp hpbound tail⟩

def run : {A : Finset (Finset V)} → Schedule A →
    (Finset V → Finset V → ℚ) → (V → ℚ) → (V → ℚ) → ℚ
  | _,.nil,_,F0,_ => ∑ v,F0 v
  | _,.cons B p _ hp _ tail,localValue,F0,F1 =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    run tail localValue (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)

/-- Exact evaluation and reconstruction, for arbitrary rational local
state values. This is the dynamic-program correctness statement itself. -/
theorem run_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ) :
    (∃ s : Selection V,Feasible A s ∧ score A localValue F0 F1 s = run schedule localValue F0 F1) ∧
    (∀ s : Selection V,Feasible A s → score A localValue F0 F1 s ≤ run schedule localValue F0 F1) := by
  induction schedule generalizing F0 F1 with
  | nil =>
    constructor
    · refine ⟨fun _ => ∅,empty_feasible,?_⟩
      simp [run,score,Used]
    · intro s _
      simp [run,score,Used]
  | cons B p hB hp hb tail ih =>
    let g0 := blockMessage B p hp false (localValue B) F0 F1
    let g1 := blockMessage B p hp true (localValue B) F0 F1
    obtain ⟨⟨r,hr,he⟩,hmax⟩ := ih (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)
    constructor
    · obtain ⟨s,hs,hval⟩ := leaf_reconstruct hB hp hb localValue F0 F1 hr
      exact ⟨s,hs,hval.trans he⟩
    · intro s hs
      exact (leaf_upper hB hp hb localValue F0 F1 hs).trans
        (hmax (remove s B) (remove_feasible hs B))

/-- Initial messages zero give the maximum of the actual compatible
selected local values, with no enumeration of all global allocations. -/
theorem run_zero_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) :
    (∃ s : Selection V,Feasible A s ∧ (∑ B ∈ A,localValue B (s B)) =
      run schedule localValue (fun _ => 0) (fun _ => 0)) ∧
    (∀ s : Selection V,Feasible A s → (∑ B ∈ A,localValue B (s B)) ≤
      run schedule localValue (fun _ => 0) (fun _ => 0)) := by
  simpa [score] using run_correct schedule localValue (fun _ => 0) (fun _ => 0)

end UnifiedPSD.BlockAllocationDP
