import RationalMatchingValues
import PairCapacityTransport

/-!
# Explicit empty/singleton/pair matching optimization

Only 1+m+m² codes are enumerated. The implementation never enumerates
all edge subsets or all MatchingState values. Exhaustivity is proved from
the graph's matching-number bound. Exact value queries can be used by the
separate deterministic reconstruction procedure.
-/

open scoped BigOperators

namespace UnifiedPSD.RankTwoMatchingOracle

open GraphPairCapacity MatchingStateReduction GeneralPairCapacity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Code := Option (G.edgeSet ⊕ (G.edgeSet × G.edgeSet))

def codeEdges : Code G → Finset G.edgeSet
  | none => ∅
  | some (.inl e) => {e}
  | some (.inr (e,f)) => if EdgeCompatible G e f then {e,f} else ∅

omit [Fintype V] [DecidableRel G.Adj] in
theorem codeEdges_eq (c : Code G) : codeEdges G c = pairState (EdgeCompatible G) c := by
  cases c with
  | none => rfl
  | some c => cases c <;> rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem codeEdges_matching (c : Code G) : IsMatching G (codeEdges G c) := by
  rw [codeEdges_eq]
  exact pairState_pairwise (EdgeCompatible G) (fun _ _ => edgeCompatible_symm G) c

def codeState (c : Code G) : MatchingState G := ⟨codeEdges G c,codeEdges_matching G c⟩

def codeVertices (c : Code G) : Finset V :=
  (codeEdges G c).biUnion (fun e => e.val.toFinset)

def codesOn (S : Finset V) : Finset (Code G) :=
  Finset.univ.filter (fun c => codeVertices G c ⊆ S)

theorem mem_codesOn (S : Finset V) (c : Code G) :
    c ∈ codesOn G S ↔ endpoints G (codeState G c) ⊆ S := by
  simp [codesOn,codeVertices,endpoints,codeState]

theorem codesOn_nonempty (S : Finset V) : (codesOn G S).Nonempty :=
  ⟨none,by simp [codesOn,codeVertices,codeEdges]⟩

def codeValue (w : G.edgeSet → ℚ) (c : Code G) : ℚ :=
  ∑ e ∈ codeEdges G c,w e

def smallMaximum (w : G.edgeSet → ℚ) (S : Finset V) : ℚ :=
  (codesOn G S).sup' (codesOn_nonempty G S) (codeValue G w)

omit [Fintype V] [DecidableRel G.Adj] in
theorem codeValue_eq (w : G.edgeSet → ℚ) (c : Code G) :
    codeValue G w c = matchingValue G w (codeState G c) := rfl

omit [DecidableEq V] in
theorem code_count : Fintype.card (Code G) =
    1 + Fintype.card G.edgeSet + (Fintype.card G.edgeSet) ^ 2 := by
  simp [Code,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,pow_two]
  omega

theorem codesOn_card (S : Finset V) : (codesOn G S).card ≤
    1 + Fintype.card G.edgeSet + (Fintype.card G.edgeSet) ^ 2 := by
  exact (Finset.card_le_univ _).trans_eq (code_count G)

/-- Every actual graph matching is represented by one explicit code when
the matching number is at most two. -/
theorem code_complete (hG : matchingNumber G ≤ 2) (M : MatchingState G) :
    ∃ c : Code G,codeState G c = M := by
  obtain ⟨c,hc⟩ := pairState_complete (EdgeCompatible G) M.val
    ((matchingNumber_le_iff G 2).mp hG M.val M.property) M.property
  refine ⟨c,Subtype.ext ?_⟩
  exact (codeEdges_eq G c).trans hc

/-- The explicit scan has the exact ordinary maximum matching value on
every selected domain, with signed rational weights and the empty state. -/
theorem smallMaximum_eq (hG : matchingNumber G ≤ 2) (w : G.edgeSet → ℚ) (S : Finset V) :
    smallMaximum G w S = matchingOptimum G w S := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro c hc
    rw [codeValue_eq]
    exact matchingValue_le_optimum G w S (codeState G c) ((mem_codesOn G S c).mp hc)
  · obtain ⟨M,hM,hval⟩ := matchingOptimum_attained G w S
    obtain ⟨c,hc⟩ := code_complete G hG M
    rw [hval,← hc,← codeValue_eq]
    exact Finset.le_sup' (f := codeValue G w) ((mem_codesOn G S c).mpr (hc ▸ hM))

theorem smallMaximum_attained (w : G.edgeSet → ℚ) (S : Finset V) :
    ∃ c ∈ codesOn G S,smallMaximum G w S = matchingValue G w (codeState G c) := by
  obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup' (codesOn_nonempty G S) (codeValue G w)
  exact ⟨c,hc,he⟩

end UnifiedPSD.RankTwoMatchingOracle
