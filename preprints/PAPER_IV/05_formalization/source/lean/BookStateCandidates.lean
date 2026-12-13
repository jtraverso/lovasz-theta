import AllocationMessages
import Mathlib.Data.Finset.Powerset

/-! # The polynomial family of selected book states -/

namespace UnifiedPSD.BookStateCandidates

variable {V : Type*} [DecidableEq V]

def smallLeaves (L : Finset V) : Finset (Finset V) := L.powerset.filter (fun T => T.card ≤ 2)

def parentSet (p : V) (t : Bool) : Finset V := if t then {p} else ∅

def candidates (a b : V) (L : Finset V) (p : V) (t : Bool) : Finset (Finset V) :=
  ((({a,b} : Finset V).powerset ×ˢ smallLeaves L).image
    (fun q => q.1 ∪ q.2 ∪ parentSet p t)).filter (fun S => decide (p ∈ S) = t)

omit [DecidableEq V] in
theorem mem_smallLeaves {L T : Finset V} : T ∈ smallLeaves L ↔ T ⊆ L ∧ T.card ≤ 2 := by
  simp [smallLeaves]

theorem smallLeaves_card (L : Finset V) :
    (smallLeaves L).card ≤ 1 + L.card + L.card.choose 2 := by
  have hsub : smallLeaves L ⊆ L.powersetCard 0 ∪ L.powersetCard 1 ∪ L.powersetCard 2 := by
    intro T hT
    obtain ⟨hTL,hcard⟩ := mem_smallLeaves.mp hT
    have hc : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hc with hc | hc | hc
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_powersetCard.mpr ⟨hTL,hc⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_powersetCard.mpr ⟨hTL,hc⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_powersetCard.mpr ⟨hTL,hc⟩))
  calc
    (smallLeaves L).card ≤ (L.powersetCard 0 ∪ L.powersetCard 1 ∪ L.powersetCard 2).card :=
      Finset.card_le_card hsub
    _ ≤ (L.powersetCard 0).card + (L.powersetCard 1).card + (L.powersetCard 2).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ = _ := by simp

theorem candidates_card (a b : V) (L : Finset V) (p : V) (t : Bool) :
    (candidates a b L p t).card ≤ 4 * (1 + L.card + L.card.choose 2) := by
  have hh : ({a,b} : Finset V).powerset.card ≤ 4 := by
    rw [Finset.card_powerset]
    have hc : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    norm_num at hp ⊢
    exact hp
  calc
    (candidates a b L p t).card ≤
        ((({a,b} : Finset V).powerset ×ˢ smallLeaves L).image
          (fun q => q.1 ∪ q.2 ∪ parentSet p t)).card := Finset.card_filter_le _ _
    _ ≤ (({a,b} : Finset V).powerset ×ˢ smallLeaves L).card := Finset.card_image_le
    _ = ({a,b} : Finset V).powerset.card * (smallLeaves L).card := Finset.card_product _ _
    _ ≤ 4 * (1 + L.card + L.card.choose 2) := Nat.mul_le_mul hh (smallLeaves_card L)

theorem candidate_vertices_le_five {a b p : V} {L S : Finset V} {t : Bool}
    (hS : S ∈ candidates a b L p t) : S.card ≤ 5 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
  have hq' := Finset.mem_product.mp hq
  have hH : q.1.card ≤ 2 := (Finset.card_le_card
    (Finset.mem_powerset.mp hq'.1)).trans Finset.card_le_two
  have hL := (mem_smallLeaves.mp hq'.2).2
  have hP : (parentSet p t).card ≤ 1 := by cases t <;> simp [parentSet]
  have hu := Finset.card_union_le q.1 q.2
  have hv := Finset.card_union_le (q.1 ∪ q.2) (parentSet p t)
  omega

/-- Every candidate is exactly one of the listed hub, small-leaf, and
required-parent choices; the parent membership is preserved explicitly. -/
theorem mem_candidates {a b p : V} {L S : Finset V} {t : Bool} :
    S ∈ candidates a b L p t ↔
      (∃ H T, H ⊆ {a,b} ∧ T ⊆ L ∧ T.card ≤ 2 ∧ S = H ∪ T ∪ parentSet p t) ∧
      decide (p ∈ S) = t := by
  simp only [candidates,Finset.mem_filter,Finset.mem_image,Finset.mem_product,
    Finset.mem_powerset,mem_smallLeaves]
  constructor
  · rintro ⟨⟨⟨H,T⟩,⟨hH,hT,hc⟩,he⟩,hp⟩
    exact ⟨⟨H,T,hH,hT,hc,he.symm⟩,hp⟩
  · rintro ⟨⟨H,T,hH,hT,hc,he⟩,hp⟩
    exact ⟨⟨(H,T),⟨hH,hT,hc⟩,he.symm⟩,hp⟩

end UnifiedPSD.BookStateCandidates
