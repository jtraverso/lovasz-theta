import BlockLeafElimination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact finite message recurrences for block allocation

The states keep an allocated parent even when its incident rows are zero.
Both recurrences are maxima over their actual finite allocation choices;
attaining choices are retained for reconstruction.
-/

open scoped BigOperators

namespace UnifiedPSD.AllocationMessages

variable {V K : Type*} [DecidableEq V]

def blockStates (B : Finset V) (p : V) (t : Bool) : Finset (Finset V) :=
  B.powerset.filter (fun S => decide (p ∈ S) = t)

theorem mem_blockStates {B S : Finset V} {p : V} {t : Bool} :
    S ∈ blockStates B p t ↔ S ⊆ B ∧ decide (p ∈ S) = t := by
  simp [blockStates]

theorem blockStates_nonempty (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool) :
    (blockStates B p t).Nonempty := by
  cases t
  · exact ⟨∅,by simp [blockStates]⟩
  · exact ⟨{p},by simp [blockStates,hp]⟩

def delta (F0 F1 : V → ℚ) (v : V) : ℚ := F1 v - F0 v

def chargedLocal (B : Finset V) (p : V) (localValue : Finset V → ℚ)
    (F0 F1 : V → ℚ) (S : Finset V) : ℚ :=
  localValue S + ∑ v ∈ S ∩ B.erase p, delta F0 F1 v

def blockMessage (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) : ℚ :=
  (∑ v ∈ B.erase p,F0 v) +
    (blockStates B p t).sup' (blockStates_nonempty B p hp t) (chargedLocal B p localValue F0 F1)

/-- The affine charge form is exactly the sum of the selected and
unselected child states. -/
theorem child_state_sum (U S : Finset V) (F0 F1 : V → ℚ) :
    (∑ v ∈ U, if v ∈ S then F1 v else F0 v) =
      (∑ v ∈ U,F0 v) + ∑ v ∈ S ∩ U,delta F0 F1 v := by
  have he : S ∩ U = U.filter (· ∈ S) := by ext v; simp [and_comm]
  rw [he,Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S <;> simp [hv,delta]

theorem blockMessage_bounds (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) (S : Finset V)
    (hS : S ∈ blockStates B p t) :
    localValue S + (∑ v ∈ B.erase p, if v ∈ S then F1 v else F0 v) ≤
      blockMessage B p hp t localValue F0 F1 := by
  rw [child_state_sum]
  have hh := Finset.le_sup' (f := chargedLocal B p localValue F0 F1) hS
  unfold blockMessage chargedLocal at *
  linarith

/-- A maximizing selected set exists in each parent state. -/
theorem blockMessage_attained (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ) :
    ∃ S ∈ blockStates B p t,
      blockMessage B p hp t localValue F0 F1 =
        localValue S + (∑ v ∈ B.erase p,if v ∈ S then F1 v else F0 v) := by
  obtain ⟨S,hS,hs⟩ := Finset.exists_mem_eq_sup' (blockStates_nonempty B p hp t)
    (chargedLocal B p localValue F0 F1)
  refine ⟨S,hS,?_⟩
  rw [child_state_sum]
  unfold blockMessage
  rw [hs]
  unfold chargedLocal
  ring

omit [DecidableEq V] in
theorem delta_nonpos {F0 F1 : V → ℚ} (h : ∀ v,F1 v ≤ F0 v) (v : V) :
    delta F0 F1 v ≤ 0 := sub_nonpos.mpr (h v)

section Vertex

variable [Fintype K] [DecidableEq K]

def choiceGain (G0 G1 : K → ℚ) : Option K → ℚ
  | none => 0
  | some B => G1 B - G0 B

def vertexBusy (G0 : K → ℚ) : ℚ := ∑ B,G0 B

def vertexFree (G0 G1 : K → ℚ) : ℚ :=
  vertexBusy G0 + Finset.univ.sup' Finset.univ_nonempty (choiceGain G0 G1)

def choiceValue (G0 G1 : K → ℚ) (choice : Option K) : ℚ :=
  ∑ B, if choice = some B then G1 B else G0 B

theorem choiceValue_eq (G0 G1 : K → ℚ) (choice : Option K) :
    choiceValue G0 G1 choice = vertexBusy G0 + choiceGain G0 G1 choice := by
  cases choice with
  | none => simp [choiceValue,vertexBusy,choiceGain]
  | some B =>
    have he : (fun C => if some B = some C then G1 C else G0 C) =
        (fun C => G0 C + if C = B then G1 B - G0 B else 0) := by
      funext C
      by_cases hc : C = B
      · subst C; simp
      · simp [hc,Ne.symm hc]
    have hs : (∑ C, if C = B then G1 B - G0 B else 0) = G1 B - G0 B := by
      rw [Finset.sum_eq_single B]
      · simp
      · intro C _ hCB
        simp [hCB]
      · intro hB
        exact (hB (Finset.mem_univ B)).elim
    rw [choiceValue,he,Finset.sum_add_distrib,hs]
    rfl

theorem choiceValue_le (G0 G1 : K → ℚ) (choice : Option K) :
    choiceValue G0 G1 choice ≤ vertexFree G0 G1 := by
  rw [choiceValue_eq]
  have hh := Finset.le_sup' (f := choiceGain G0 G1) (Finset.mem_univ choice)
  unfold vertexFree
  linarith

theorem vertexFree_attained (G0 G1 : K → ℚ) :
    ∃ choice : Option K, vertexFree G0 G1 = choiceValue G0 G1 choice := by
  obtain ⟨choice,_,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (choiceGain G0 G1)
  refine ⟨choice,?_⟩
  rw [choiceValue_eq,vertexFree,he]

theorem vertexBusy_le_free (G0 G1 : K → ℚ) : vertexBusy G0 ≤ vertexFree G0 G1 := by
  have hh := choiceValue_le G0 G1 none
  simpa [choiceValue,vertexBusy] using hh

/-- Incrementally adding a child block gives the usual two-state update. -/
theorem two_state_update (F0 F1 G0 G1 : ℚ) :
    max (F0 + G0) (F1 + G1) = (F1 + G0) + max (F0 - F1) (G1 - G0) := by
  rw [add_max]
  congr 1 <;> ring

end Vertex

/-- Releasing vertices with nonpositive charges can only improve the
charged local objective when its edge value does not decrease. -/
theorem chargedLocal_mono_release (B : Finset V) (p : V)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hdelta : ∀ v, F1 v ≤ F0 v) {S T : Finset V} (hTS : T ⊆ S)
    (hval : localValue S ≤ localValue T) :
    chargedLocal B p localValue F0 F1 S ≤ chargedLocal B p localValue F0 F1 T := by
  apply add_le_add hval
  apply Finset.sum_le_sum_of_subset_of_nonpos
  · exact Finset.inter_subset_inter hTS (Finset.Subset.refl _)
  · intro v _ _
    exact delta_nonpos hdelta v

end UnifiedPSD.AllocationMessages
