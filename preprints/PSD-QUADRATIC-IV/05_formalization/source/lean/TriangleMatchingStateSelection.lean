import TriangleFreeFastMessages

/-! # A maximum modified-weight matching recovers the selected state -/

open scoped BigOperators
namespace UnifiedPSD.TriangleMatchingStateSelection
open MatchingStateReduction TriangleFreeFastMessages AllocationMessages
open GraphPairCapacity GraphSelectedValue GraphBlockGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem selectedFromMatching_correct (w : G.edgeSet → ℚ) {B : Finset V}
    (hB : (blockGraph G B).CliqueFree 3) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ⊆ B,(localValue S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)
    (hfree : ∀ v,F1 v ≤ F0 v)
    (M : MatchingState G) (hMS : endpoints G M ⊆ stateDomain B p t)
    (hscore : matchingValue G (modifiedWeight G w (parentCharge F0 F1 p)) M =
      matchingOptimum G (modifiedWeight G w (parentCharge F0 F1 p)) (stateDomain B p t)) :
    blockMessage B p hp t localValue F0 F1 =
      localValue (selectedFromMatching G p t M) +
        ∑ v ∈ B.erase p,if v ∈ selectedFromMatching G p t M then F1 v else F0 v := by
  have hmem : (selectedFromMatching G p t M) ∈ blockStates B p t := selectedFromMatching_mem G B p hp t M hMS
  have hSB : (selectedFromMatching G p t M) ⊆ B := (mem_blockStates.mp hmem).1
  have hp0 : (parentCharge F0 F1 p) p = 0 := by simp [parentCharge]
  have hl : localValue (selectedFromMatching G p t M) = matchingOptimum G w (selectedFromMatching G p t M) := Rat.cast_injective
    ((hlocal (selectedFromMatching G p t M) hSB).trans (selectedValue_cast_matching G w hB hSB))
  change blockMessage B p hp t localValue F0 F1 =
    localValue (selectedFromMatching G p t M) + ∑ v ∈ B.erase p,if v ∈ (selectedFromMatching G p t M) then F1 v else F0 v
  apply le_antisymm
  · rw [← matchingBlockMessage_eq G w hB p hp t localValue F0 F1 hlocal hfree]
    change (∑ v ∈ B.erase p,F0 v) + matchingOptimum G (modifiedWeight G w (parentCharge F0 F1 p)) _ ≤ _
    rw [← hscore]
    calc
      _ ≤ (∑ v ∈ B.erase p,F0 v) + chargedValue G w (parentCharge F0 F1 p) (selectedFromMatching G p t M) :=
        by
          have hbound := modifiedValue_le_selectedValue G w (parentCharge F0 F1 p) p hp0 t M
          exact add_le_add (le_refl (∑ v ∈ B.erase p,F0 v)) hbound
      _ = _ := by
        rw [chargedValue,← hl,charge_eq_children (parentCharge F0 F1 p) B (selectedFromMatching G p t M) p hSB hp0,child_state_sum]
        have hc : (∑ v ∈ (selectedFromMatching G p t M) ∩ B.erase p,parentCharge F0 F1 p v) =
            ∑ v ∈ (selectedFromMatching G p t M) ∩ B.erase p,delta F0 F1 v := by
          apply Finset.sum_congr rfl
          intro v hv
          have hn := (Finset.mem_erase.mp (Finset.mem_inter.mp hv).2).1
          simp [parentCharge,hn]
        rw [hc]
        ring
  · exact blockMessage_bounds B p hp t localValue F0 F1 (selectedFromMatching G p t M) hmem

end UnifiedPSD.TriangleMatchingStateSelection
