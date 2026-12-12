import BlockAllocationDP

/-!
# Executable selected-set reconstruction

The algorithm stores the two local selected sets at each elimination step
and reconstructs one compatible selection.  Numerical operations use only
rational values.  The local selector is an explicit implementation
parameter, whose contract is checked separately for each block class.
-/

open scoped BigOperators

namespace UnifiedPSD.ConstructiveAllocationDP

open BlockAllocationDP BlockAllocationStates BlockLeafMessages
open BlockLeafElimination AllocationMessages

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Selector (V : Type*) :=
  (B : Finset V) → (p : V) → p ∈ B → Bool → (V → ℚ) → (V → ℚ) → Finset V

def localScore (B : Finset V) (p : V) (localValue : Finset V → ℚ)
    (F0 F1 : V → ℚ) (S : Finset V) : ℚ :=
  localValue S + ∑ v ∈ B.erase p,if v ∈ S then F1 v else F0 v

def SelectorCorrect (A : Finset (Finset V))
    (localValue : Finset V → Finset V → ℚ) (select : Selector V) : Prop :=
  ∀ B ∈ A,∀ p (hp : p ∈ B) t F0 F1,(∀ v,F1 v ≤ F0 v) →
    select B p hp t F0 F1 ∈ blockStates B p t ∧
    localScore B p (localValue B) F0 F1 (select B p hp t F0 F1) =
      blockMessage B p hp t (localValue B) F0 F1

def recoverLeaf (A : Finset (Finset V)) (B : Finset V) (p : V)
    (r : Selection V) (S0 S1 : Finset V) (F0 F1 : V → ℚ) (g0 g1 : ℚ) : Selection V :=
  insert r B (if Used (A.erase B) r p then S0
    else if F0 p + g0 ≤ F1 p + g1 then S1 else S0)

theorem recoverLeaf_correct {A : Finset (Finset V)} {B : Finset V} {p : V}
    (hB : B ∈ A) (hp : p ∈ B) (hboundary : boundary A B ∅ ⊆ {p})
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ)
    {r : Selection V} (hr : Feasible (A.erase B) r)
    (S0 S1 : Finset V) (hS0 : S0 ∈ blockStates B p false)
    (hS1 : S1 ∈ blockStates B p true) :
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    Feasible A (recoverLeaf A B p r S0 S1 F0 F1 g0 g1) ∧
    score A localValue F0 F1 (recoverLeaf A B p r S0 S1 F0 F1 g0 g1) =
      score (A.erase B) localValue (updateFree B p F0 F1 g0 g1)
        (updateBusy B p F1 g0) r := by
  dsimp only
  let g0 := localScore B p (localValue B) F0 F1 S0
  let g1 := localScore B p (localValue B) F0 F1 S1
  have h0 := mem_blockStates.mp hS0
  have h1 := mem_blockStates.mp hS1
  have hp0 : p ∉ S0 := by simpa using h0.2
  have hp1 : p ∈ S1 := by simpa using h1.2
  change Feasible A (recoverLeaf A B p r S0 S1 F0 F1 g0 g1) ∧
    score A localValue F0 F1 (recoverLeaf A B p r S0 S1 F0 F1 g0 g1) =
      score (A.erase B) localValue (updateFree B p F0 F1 g0 g1)
        (updateBusy B p F1 g0) r
  by_cases hused : Used (A.erase B) r p
  · simp only [recoverLeaf,ite_eq_left hused]
    refine ⟨(insert_feasible_iff hB h0.1 hboundary hr).mpr (fun hh => (hp0 hh).elim),?_⟩
    rw [score_insert hB hp h0.1 hboundary hr,score_updated _ _ _ hp]
    simp only [hp0,hused,false_or,ite_true]
    change _ + _ + g0 = _ + _
    ring
  · by_cases hmax : F0 p + g0 ≤ F1 p + g1
    · simp only [recoverLeaf,ite_eq_right hused,ite_eq_left hmax]
      refine ⟨(insert_feasible_iff hB h1.1 hboundary hr).mpr (fun _ => hused),?_⟩
      rw [score_insert hB hp h1.1 hboundary hr,score_updated _ _ _ hp]
      simp only [hp1,hused,true_or,ite_true,ite_false,max_eq_right hmax]
      change _ + _ + g1 = _ + _
      ring
    · simp only [recoverLeaf,ite_eq_right hused,ite_eq_right hmax]
      refine ⟨(insert_feasible_iff hB h0.1 hboundary hr).mpr (fun _ => hused),?_⟩
      rw [score_insert hB hp h0.1 hboundary hr,score_updated _ _ _ hp]
      simp only [hp0,hused,false_or,ite_false,max_eq_left (le_of_not_ge hmax)]
      change _ + _ + g0 = _ + _
      ring

/-- Both local sets are retained across the recursive call.  Returning the
selection requires no PSD matrix, real arithmetic, or noncomputable choice. -/
def runRecover : {A : Finset (Finset V)} → Schedule A →
    (Finset V → Finset V → ℚ) → Selector V →
    (V → ℚ) → (V → ℚ) → ℚ × Selection V
  | _,.nil,_,_,F0,_ => (∑ v,F0 v,fun _ => ∅)
  | A,.cons B p _ hp _ tail,localValue,select,F0,F1 =>
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    let result := runRecover tail localValue select
      (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0)
    (result.1,recoverLeaf A B p result.2 S0 S1 F0 F1 g0 g1)

theorem runRecover_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (hselect : SelectorCorrect A localValue select)
    (F0 F1 : V → ℚ) (hfree : ∀ v,F1 v ≤ F0 v) :
    let result := runRecover schedule localValue select F0 F1
    Feasible A result.2 ∧ score A localValue F0 F1 result.2 = result.1 ∧
      result.1 = run schedule localValue F0 F1 := by
  induction schedule generalizing F0 F1 with
  | nil =>
    refine ⟨empty_feasible,?_,rfl⟩
    simp [runRecover,score,Used]
  | @cons A B p hB hp hb tail ih =>
    let S0 := select B p hp false F0 F1
    let S1 := select B p hp true F0 F1
    let g0 := localScore B p (localValue B) F0 F1 S0
    let g1 := localScore B p (localValue B) F0 F1 S1
    let H0 := updateFree B p F0 F1 g0 g1
    let H1 := updateBusy B p F1 g0
    let result := runRecover tail localValue select H0 H1
    have hs0 := hselect B hB p hp false F0 F1 hfree
    have hs1 := hselect B hB p hp true F0 F1 hfree
    have hrest : SelectorCorrect (A.erase B) localValue select :=
      fun C hC => hselect C (Finset.mem_of_mem_erase hC)
    have hr := ih hrest H0 H1 (update_free_ge_busy B p F0 F1 g0 g1 hfree)
    have hrec := recoverLeaf_correct hB hp hb localValue F0 F1 hr.1
      S0 S1 hs0.1 hs1.1
    refine ⟨hrec.1,hrec.2.trans hr.2.1,?_⟩
    change result.1 = _
    rw [hr.2.2]
    simp only [H0,H1,g0,g1,S0,S1,hs0.2,hs1.2,run]

/-- The computed result is a globally optimal compatible selection for
the exact allocation problem.  Local algorithm contracts remain explicit. -/
theorem runRecover_zero_correct {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ) (select : Selector V)
    (hselect : SelectorCorrect A localValue select) :
    let result := runRecover schedule localValue select (fun _ => 0) (fun _ => 0)
    Feasible A result.2 ∧ (∑ B ∈ A,localValue B (result.2 B)) = result.1 ∧
      result.1 = run schedule localValue (fun _ => 0) (fun _ => 0) ∧
      ∀ s : Selection V,Feasible A s → (∑ B ∈ A,localValue B (s B)) ≤ result.1 := by
  have h := runRecover_correct schedule localValue select hselect
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
  refine ⟨h.1,?_,h.2.2,?_⟩
  · simpa [score] using h.2.1
  · intro s hs
    rw [h.2.2]
    exact (run_zero_correct schedule localValue).2 s hs

end UnifiedPSD.ConstructiveAllocationDP
