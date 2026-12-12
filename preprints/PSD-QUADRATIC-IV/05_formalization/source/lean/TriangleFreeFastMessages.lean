import TriangleFreeSelectedReduction
import RationalMatchingValues
import AllocationMessages

/-! # The rational block recurrence is one exact modified-weight matching call -/

open scoped BigOperators

namespace UnifiedPSD.TriangleFreeFastMessages

open AllocationMessages MatchingStateReduction TriangleFreeSelectedReduction
open GraphSelectedValue GraphBlockGraphs RationalMatchingValues

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def parentCharge (F0 F1 : V → ℚ) (p v : V) : ℚ :=
  if v = p then 0 else delta F0 F1 v

def matchingBlockMessage (w : G.edgeSet → ℚ) (B : Finset V) (p : V) (t : Bool)
    (F0 F1 : V → ℚ) : ℚ :=
  (∑ v ∈ B.erase p,F0 v) +
    matchingOptimum G (modifiedWeight G w (parentCharge F0 F1 p)) (stateDomain B p t)

theorem selectedValue_cast_matching (w : G.edgeSet → ℚ) {S B : Finset V}
    (hB : (blockGraph G B).CliqueFree 3) (hSB : S ⊆ B) :
    selectedValue G (fun e => (w e : ℝ)) S = ((matchingOptimum G w S : ℚ) : ℝ) := by
  rw [cast_matchingOptimum]
  apply selectedValue_eq_matchingOptimum
  apply SimpleGraph.CliqueFree.anti (show blockGraph G S ≤ blockGraph G B from ?_) hB
  intro u v ha
  exact ⟨ha.1,hSB ha.2.1,hSB ha.2.2⟩

theorem matchingBlockMessage_eq (w : G.edgeSet → ℚ)
    {B : Finset V} (hB : (blockGraph G B).CliqueFree 3) (p : V) (hp : p ∈ B)
    (t : Bool) (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (hfree : ∀ v,F1 v ≤ F0 v) :
    matchingBlockMessage G w B p t F0 F1 = blockMessage B p hp t localValue F0 F1 := by
  have hΔ (v : V) : parentCharge F0 F1 p v ≤ 0 := by
    unfold parentCharge
    split_ifs
    · exact le_rfl
    · exact delta_nonpos hfree v
  have hp0 : parentCharge F0 F1 p p = 0 := by simp [parentCharge]
  unfold matchingBlockMessage
  rw [← selectedOptimum_eq_modifiedMatching G w (parentCharge F0 F1 p) B p hp t
    (fun v _ => hΔ v) hp0]
  unfold blockMessage selectedOptimum
  congr 1
  apply Finset.sup'_congr
  · rfl
  intro S hS
  have hSB : S ⊆ B := (mem_selectedSets B S p t).mp hS |>.1
  have hl : localValue S = matchingOptimum G w S := Rat.cast_injective
    ((hlocal S hSB).trans (selectedValue_cast_matching G w hB hSB))
  unfold chargedValue chargedLocal
  rw [hl,charge_eq_children (parentCharge F0 F1 p) B S p hSB hp0]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  have hvp := (Finset.mem_erase.mp (Finset.mem_inter.mp hv).2).1
  simp [parentCharge,hvp]

end

end UnifiedPSD.TriangleFreeFastMessages
