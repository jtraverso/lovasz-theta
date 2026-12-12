import GraphReciprocal
import GraphPairCapacity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Eliminating nonpositive allocation charges from a matching state

This is the exact combinatorial reduction behind equation (3.10).  It
applies to every graph: the triangle-free hypothesis is used separately to
identify the selected PSD optimum with a matching optimum.  All maxima here
are over actual finite sets of actual graph matchings, and attaining states
are supplied explicitly.  The coefficient field may be either ℚ or ℝ.
-/

open scoped BigOperators

namespace UnifiedPSD.MatchingStateReduction

open GraphPairCapacity GraphReciprocal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def endpoints (M : MatchingState G) : Finset V :=
  M.val.biUnion (fun e => e.val.toFinset)

def emptyMatching : MatchingState G := ⟨∅, by simp [IsMatching]⟩

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem endpoints_empty : endpoints G (emptyMatching G) = ∅ := by
  simp [endpoints, emptyMatching]

def matchingsOn (S : Finset V) : Finset (MatchingState G) :=
  Finset.univ.filter (fun M => endpoints G M ⊆ S)

theorem mem_matchingsOn (S : Finset V) (M : MatchingState G) :
    M ∈ matchingsOn G S ↔ endpoints G M ⊆ S := by
  simp [matchingsOn]

theorem matchingsOn_nonempty (S : Finset V) : (matchingsOn G S).Nonempty :=
  ⟨emptyMatching G, (mem_matchingsOn G S _).mpr (by simp)⟩

def matchingValue (w : G.edgeSet → K) (M : MatchingState G) : K :=
  ∑ e ∈ M.val, w e

def matchingOptimum (w : G.edgeSet → K) (S : Finset V) : K :=
  (matchingsOn G S).sup' (matchingsOn_nonempty G S) (matchingValue G w)

omit [IsStrictOrderedRing K] in
theorem matchingValue_le_optimum (w : G.edgeSet → K) (S : Finset V)
    (M : MatchingState G) (hM : endpoints G M ⊆ S) :
    matchingValue G w M ≤ matchingOptimum G w S :=
  Finset.le_sup' (matchingValue G w) ((mem_matchingsOn G S M).mpr hM)

omit [IsStrictOrderedRing K] in
theorem matchingOptimum_attained (w : G.edgeSet → K) (S : Finset V) :
    ∃ M : MatchingState G, endpoints G M ⊆ S ∧
      matchingOptimum G w S = matchingValue G w M := by
  obtain ⟨M, hM, he⟩ := Finset.exists_mem_eq_sup' (matchingsOn_nonempty G S) (matchingValue G w)
  exact ⟨M, (mem_matchingsOn G S M).mp hM, he⟩

def modifiedWeight (w : G.edgeSet → K) (Δ : V → K) (e : G.edgeSet) : K :=
  w e + Δ (edgeLeft G e) + Δ (edgeRight G e)

omit [Fintype V] [DecidableRel G.Adj] [LinearOrder K] [IsStrictOrderedRing K] in
theorem endpoint_charge_sum (M : MatchingState G) (Δ : V → K) :
    (∑ v ∈ endpoints G M, Δ v) =
      ∑ e ∈ M.val, (Δ (edgeLeft G e) + Δ (edgeRight G e)) := by
  unfold endpoints
  rw [Finset.sum_biUnion M.property]
  apply Finset.sum_congr rfl
  intro e _
  rw [edge_toFinset]
  simp [edge_endpoints_distinct G e]

omit [Fintype V] [DecidableRel G.Adj] [LinearOrder K] [IsStrictOrderedRing K] in
theorem modifiedValue (w : G.edgeSet → K) (Δ : V → K) (M : MatchingState G) :
    matchingValue G (modifiedWeight G w Δ) M =
      matchingValue G w M + ∑ v ∈ endpoints G M, Δ v := by
  rw [endpoint_charge_sum]
  simp only [matchingValue, modifiedWeight, Finset.sum_add_distrib]
  ring

omit [Fintype V] [DecidableRel G.Adj] in
def selectedSets (B : Finset V) (p : V) (t : Bool) : Finset (Finset V) :=
  B.powerset.filter (fun S => decide (p ∈ S) = t)

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_selectedSets (B S : Finset V) (p : V) (t : Bool) :
    S ∈ selectedSets B p t ↔ S ⊆ B ∧ decide (p ∈ S) = t := by
  simp [selectedSets]

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedSets_nonempty (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool) :
    (selectedSets B p t).Nonempty := by
  cases t
  · exact ⟨∅, by simp [selectedSets]⟩
  · exact ⟨{p}, by simp [selectedSets, hp]⟩

def chargedValue (w : G.edgeSet → K) (Δ : V → K) (S : Finset V) : K :=
  matchingOptimum G w S + ∑ v ∈ S, Δ v

def selectedOptimum (w : G.edgeSet → K) (Δ : V → K)
    (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool) : K :=
  (selectedSets B p t).sup' (selectedSets_nonempty B p hp t) (chargedValue G w Δ)

omit [Fintype V] [DecidableRel G.Adj] in
def stateDomain (B : Finset V) (p : V) (t : Bool) : Finset V :=
  if t then B else B.erase p

omit [Fintype V] [DecidableRel G.Adj] in
theorem selected_subset_stateDomain {B S : Finset V} {p : V} {t : Bool}
    (hS : S ∈ selectedSets B p t) : S ⊆ stateDomain B p t := by
  have hs := (mem_selectedSets B S p t).mp hS
  cases t
  · have hp : p ∉ S := by simpa using hs.2
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun he => hp (he ▸ hv), hs.1 hv⟩
  · exact hs.1

theorem chargedValue_le_modifiedOptimum (w : G.edgeSet → K) (Δ : V → K)
    (B : Finset V) (p : V) (t : Bool) (hΔ : ∀ v ∈ B, Δ v ≤ 0)
    (S : Finset V) (hS : S ∈ selectedSets B p t) :
    chargedValue G w Δ S ≤ matchingOptimum G (modifiedWeight G w Δ) (stateDomain B p t) := by
  obtain ⟨M, hMS, hmax⟩ := matchingOptimum_attained G w S
  have hSB := (mem_selectedSets B S p t).mp hS |>.1
  have hcharge : (∑ v ∈ S, Δ v) ≤ ∑ v ∈ endpoints G M, Δ v :=
    Finset.sum_le_sum_of_subset_of_nonpos hMS (fun v hv _ => hΔ v (hSB hv))
  calc
    chargedValue G w Δ S = matchingValue G w M + ∑ v ∈ S, Δ v := by
      rw [chargedValue, hmax]
    _ ≤ matchingValue G w M + ∑ v ∈ endpoints G M, Δ v := add_le_add le_rfl hcharge
    _ = matchingValue G (modifiedWeight G w Δ) M := (modifiedValue G w Δ M).symm
    _ ≤ matchingOptimum G (modifiedWeight G w Δ) (stateDomain B p t) :=
      matchingValue_le_optimum G _ _ M (hMS.trans (selected_subset_stateDomain hS))

def selectedFromMatching (p : V) (t : Bool) (M : MatchingState G) : Finset V :=
  if t then insert p (endpoints G M) else endpoints G M

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedFromMatching_mem (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (M : MatchingState G) (hM : endpoints G M ⊆ stateDomain B p t) :
    selectedFromMatching G p t M ∈ selectedSets B p t := by
  apply (mem_selectedSets _ _ _ _).mpr
  cases t
  · have hpM : p ∉ endpoints G M := fun h => (Finset.mem_erase.mp (hM h)).1 rfl
    exact ⟨hM.trans (Finset.erase_subset _ _), by simpa [selectedFromMatching] using hpM⟩
  · exact ⟨Finset.insert_subset_iff.mpr ⟨hp, hM⟩, by simp [selectedFromMatching]⟩

omit [Fintype V] [DecidableRel G.Adj] [LinearOrder K] [IsStrictOrderedRing K] in
theorem selectedFromMatching_charge (Δ : V → K) (p : V) (hΔp : Δ p = 0)
    (t : Bool) (M : MatchingState G) :
    (∑ v ∈ selectedFromMatching G p t M, Δ v) = ∑ v ∈ endpoints G M, Δ v := by
  cases t
  · rfl
  · change (∑ v ∈ insert p (endpoints G M), Δ v) = _
    by_cases hp : p ∈ endpoints G M
    · rw [Finset.insert_eq_of_mem hp]
    · rw [Finset.sum_insert hp, hΔp, zero_add]

theorem modifiedValue_le_selectedValue (w : G.edgeSet → K) (Δ : V → K)
    (p : V) (hΔp : Δ p = 0) (t : Bool) (M : MatchingState G) :
    matchingValue G (modifiedWeight G w Δ) M ≤
      chargedValue G w Δ (selectedFromMatching G p t M) := by
  rw [modifiedValue, chargedValue, selectedFromMatching_charge G Δ p hΔp]
  apply add_le_add _ le_rfl
  apply matchingValue_le_optimum
  cases t
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

/-- Equation (3.10): selecting arbitrary vertices with nonpositive charges
is exactly one ordinary matching optimization on B or B-p. -/
theorem selectedOptimum_eq_modifiedMatching (w : G.edgeSet → K) (Δ : V → K)
    (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (hΔ : ∀ v ∈ B, Δ v ≤ 0) (hΔp : Δ p = 0) :
    selectedOptimum G w Δ B p hp t =
      matchingOptimum G (modifiedWeight G w Δ) (stateDomain B p t) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro S hS
    exact chargedValue_le_modifiedOptimum G w Δ B p t hΔ S hS
  · obtain ⟨M, hM, he⟩ := matchingOptimum_attained G (modifiedWeight G w Δ) (stateDomain B p t)
    rw [he]
    exact (modifiedValue_le_selectedValue G w Δ p hΔp t M).trans
      (Finset.le_sup' (chargedValue G w Δ) (selectedFromMatching_mem G B p hp t M hM))

/-- Backtracking retains the required parent even when it is unmatched. -/
theorem selectedOptimum_attained_by_matching (w : G.edgeSet → K) (Δ : V → K)
    (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (hΔ : ∀ v ∈ B, Δ v ≤ 0) (hΔp : Δ p = 0) :
    ∃ M : MatchingState G, endpoints G M ⊆ stateDomain B p t ∧
      selectedFromMatching G p t M ∈ selectedSets B p t ∧
      selectedOptimum G w Δ B p hp t =
        chargedValue G w Δ (selectedFromMatching G p t M) ∧
      matchingOptimum G (modifiedWeight G w Δ) (stateDomain B p t) =
        matchingValue G (modifiedWeight G w Δ) M := by
  obtain ⟨M, hM, he⟩ := matchingOptimum_attained G (modifiedWeight G w Δ) (stateDomain B p t)
  have hS := selectedFromMatching_mem G B p hp t M hM
  refine ⟨M, hM, hS, ?_, he⟩
  apply le_antisymm
  · rw [selectedOptimum_eq_modifiedMatching G w Δ B p hp t hΔ hΔp, he]
    exact modifiedValue_le_selectedValue G w Δ p hΔp t M
  · exact Finset.le_sup' (chargedValue G w Δ) hS

omit [Fintype V] [DecidableRel G.Adj] [LinearOrder K] [IsStrictOrderedRing K] in
theorem charge_eq_children (Δ : V → K) (B S : Finset V) (p : V)
    (hSB : S ⊆ B) (hΔp : Δ p = 0) :
    (∑ v ∈ S, Δ v) = ∑ v ∈ S ∩ B.erase p, Δ v := by
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro v hv hn
  have hvp : v = p := by
    by_contra h
    exact hn (Finset.mem_inter.mpr ⟨hv, Finset.mem_erase.mpr ⟨h, hSB hv⟩⟩)
  simpa only [hvp] using hΔp

end

end UnifiedPSD.MatchingStateReduction
