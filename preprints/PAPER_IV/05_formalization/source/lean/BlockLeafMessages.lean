import BlockAllocationStates

/-! # Exact elimination of a leaf block, including reconstruction -/

open scoped BigOperators

namespace UnifiedPSD.BlockLeafMessages

open BlockLeafElimination BlockAllocationStates AllocationMessages

variable {V : Type*} [Fintype V] [DecidableEq V]

def updateFree (B : Finset V) (p : V) (F0 F1 : V → ℚ) (g0 g1 : ℚ) : V → ℚ :=
  fun v => if v = p then max (F0 p + g0) (F1 p + g1) else if v ∈ B then 0 else F0 v

def updateBusy (B : Finset V) (p : V) (F1 : V → ℚ) (g0 : ℚ) : V → ℚ :=
  fun v => if v = p then F1 p + g0 else if v ∈ B then 0 else F1 v

theorem score_updated (A : Finset (Finset V)) (B : Finset V) (p : V) (hp : p ∈ B)
    (s : Selection V) (localValue : Finset V → Finset V → ℚ)
    (F0 F1 : V → ℚ) (g0 g1 : ℚ) :
    score A localValue (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0) s =
      score A localValue (outside B F0) (outside B F1) s +
      (if Used A s p then F1 p + g0 else max (F0 p + g0) (F1 p + g1)) := by
  classical
  have hpoint (v : V) :
      (if Used A s v then updateBusy B p F1 g0 v else updateFree B p F0 F1 g0 g1 v) =
      (if Used A s v then outside B F1 v else outside B F0 v) +
      (if v = p then (if Used A s p then F1 p + g0 else max (F0 p + g0) (F1 p + g1)) else 0) := by
    by_cases hvp : v = p
    · subst v; simp [updateBusy,updateFree,outside,hp]
    · by_cases hvB : v ∈ B <;> simp [updateBusy,updateFree,outside,hvp,hvB]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib] at hsum
  have hsingle : (∑ v : V, if v = p then
      (if Used A s p then F1 p + g0 else max (F0 p + g0) (F1 p + g1)) else 0) =
      (if Used A s p then F1 p + g0 else max (F0 p + g0) (F1 p + g1)) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro v _ hvp; simp [hvp]
    · intro hh; exact (hh (Finset.mem_univ p)).elim
  rw [hsingle] at hsum
  simp only [score]
  rw [hsum]
  ring

theorem leaf_upper {A : Finset (Finset V)} {B : Finset V} {p : V}
    (hB : B ∈ A) (hp : p ∈ B) (hboundary : boundary A B ∅ ⊆ {p})
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ)
    {s : Selection V} (hs : Feasible A s) :
    score A localValue F0 F1 s ≤
      score (A.erase B) localValue
        (updateFree B p F0 F1 (blockMessage B p hp false (localValue B) F0 F1)
          (blockMessage B p hp true (localValue B) F0 F1))
        (updateBusy B p F1 (blockMessage B p hp false (localValue B) F0 F1)) (remove s B) := by
  classical
  let r := remove s B
  let S := s B
  have hr : Feasible (A.erase B) r := remove_feasible hs B
  have hSB : S ⊆ B := hs.1 B hB
  have he : insert r B S = s := insert_remove s B
  have hcompat := (insert_feasible_iff hB hSB hboundary hr).mp (he ▸ hs)
  change _ ≤ score (A.erase B) localValue
    (updateFree B p F0 F1 (blockMessage B p hp false (localValue B) F0 F1)
      (blockMessage B p hp true (localValue B) F0 F1))
    (updateBusy B p F1 (blockMessage B p hp false (localValue B) F0 F1)) r
  conv_lhs => rw [← he,score_insert hB hp hSB hboundary hr]
  rw [score_updated _ _ _ hp]
  by_cases hused : Used (A.erase B) r p
  · have hpS : p ∉ S := fun hh => hcompat hh hused
    have hstate : S ∈ blockStates B p false := mem_blockStates.mpr ⟨hSB,by simp [hpS]⟩
    have hb := blockMessage_bounds B p hp false (localValue B) F0 F1 S hstate
    simp only [hpS,hused,false_or,ite_true]
    linarith
  · by_cases hpS : p ∈ S
    · have hstate : S ∈ blockStates B p true := mem_blockStates.mpr ⟨hSB,by simp [hpS]⟩
      have hb := blockMessage_bounds B p hp true (localValue B) F0 F1 S hstate
      have hm := le_max_right (F0 p + blockMessage B p hp false (localValue B) F0 F1)
        (F1 p + blockMessage B p hp true (localValue B) F0 F1)
      simp only [hpS,hused,true_or,ite_true,ite_false]
      linarith
    · have hstate : S ∈ blockStates B p false := mem_blockStates.mpr ⟨hSB,by simp [hpS]⟩
      have hb := blockMessage_bounds B p hp false (localValue B) F0 F1 S hstate
      have hm := le_max_left (F0 p + blockMessage B p hp false (localValue B) F0 F1)
        (F1 p + blockMessage B p hp true (localValue B) F0 F1)
      simp only [hpS,hused,false_or,ite_false]
      linarith

/-- Every optimal state of the remaining problem can be extended to
an equally valuable feasible state before the leaf was removed. -/
theorem leaf_reconstruct {A : Finset (Finset V)} {B : Finset V} {p : V}
    (hB : B ∈ A) (hp : p ∈ B) (hboundary : boundary A B ∅ ⊆ {p})
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ)
    {r : Selection V} (hr : Feasible (A.erase B) r) :
    ∃ s : Selection V, Feasible A s ∧
      score A localValue F0 F1 s =
        score (A.erase B) localValue
          (updateFree B p F0 F1 (blockMessage B p hp false (localValue B) F0 F1)
            (blockMessage B p hp true (localValue B) F0 F1))
          (updateBusy B p F1 (blockMessage B p hp false (localValue B) F0 F1)) r := by
  classical
  let g0 := blockMessage B p hp false (localValue B) F0 F1
  let g1 := blockMessage B p hp true (localValue B) F0 F1
  have build (t : Bool) (hallow : t = true → ¬ Used (A.erase B) r p)
      (hchoice : (if Used (A.erase B) r p then F1 p + g0 else max (F0 p + g0) (F1 p + g1)) =
        (if t = true ∨ Used (A.erase B) r p then F1 p else F0 p) +
          blockMessage B p hp t (localValue B) F0 F1) :
      ∃ s : Selection V, Feasible A s ∧
        score A localValue F0 F1 s =
        score (A.erase B) localValue (updateFree B p F0 F1 g0 g1) (updateBusy B p F1 g0) r := by
    obtain ⟨S,hS,hval⟩ := blockMessage_attained B p hp t (localValue B) F0 F1
    have hS' := mem_blockStates.mp hS
    have hpt : p ∈ S ↔ t = true := by
      rw [← hS'.2]
      simp
    refine ⟨insert r B S,(insert_feasible_iff hB hS'.1 hboundary hr).mpr
      (fun hpS => hallow (hpt.mp hpS)),?_⟩
    rw [score_insert hB hp hS'.1 hboundary hr,score_updated _ _ _ hp,hchoice,hval]
    simp only [hpt]
    ring
  by_cases hused : Used (A.erase B) r p
  · apply build false (by simp)
    simp [hused,g0]
  · by_cases hmax : F0 p + g0 ≤ F1 p + g1
    · apply build true (fun _ => hused)
      simp [hused,max_eq_right hmax,g1]
    · apply build false (by simp)
      simp [hused,max_eq_left (le_of_not_ge hmax),g0]

omit [Fintype V] in
theorem update_free_ge_busy (B : Finset V) (p : V) (F0 F1 : V → ℚ) (g0 g1 : ℚ)
    (h : ∀ v,F1 v ≤ F0 v) :
    ∀ v,updateBusy B p F1 g0 v ≤ updateFree B p F0 F1 g0 g1 v := by
  intro v
  by_cases hvp : v = p
  · subst v
    simp only [updateBusy,updateFree,ite_true]
    have hm := le_max_left (F0 p + g0) (F1 p + g1)
    have hv := h p
    linarith
  · simp only [updateBusy,updateFree,hvp,ite_false]
    split_ifs
    · exact le_rfl
    · exact h v

end UnifiedPSD.BlockLeafMessages
