import BookStateCandidates

/-!
# Explicit polynomial enumeration of selected book candidates

The implementation generates zero, one, or two leaves directly. It never
constructs the powerset of the leaf set. Repetitions in the ordered pair
list are removed by finite-set insertion; they do not alter the domain.
-/

namespace UnifiedPSD.BookCandidateEnumeration

open BookStateCandidates

variable {V : Type*} [DecidableEq V]

def explicitSmallLeaves (L : Finset V) : Finset (Finset V) :=
  {∅} ∪ L.image (fun v => {v}) ∪ (L ×ˢ L).image (fun q => {q.1,q.2})

theorem explicitSmallLeaves_eq (L : Finset V) : explicitSmallLeaves L = smallLeaves L := by
  ext T
  constructor
  · intro hT
    rcases Finset.mem_union.mp hT with hT | hT
    · rcases Finset.mem_union.mp hT with hT | hT
      · have he : T = ∅ := Finset.mem_singleton.mp hT
        subst T
        exact mem_smallLeaves.mpr ⟨by simp,by simp⟩
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hT
        exact mem_smallLeaves.mpr ⟨by simpa using hv,by simp⟩
    · obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      exact mem_smallLeaves.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨hu,Finset.singleton_subset_iff.mpr hv⟩,Finset.card_le_two⟩
  · intro hT
    obtain ⟨hTL,hcard⟩ := mem_smallLeaves.mp hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · by_cases hc : T.card = 1
      · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
        have hv : v ∈ L := hTL (Finset.mem_singleton_self _)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
      · have htwo : T.card = 2 := by have hp := hne.card_pos; omega
        obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp htwo
        have hu : u ∈ L := hTL (by simp)
        have hv : v ∈ L := hTL (by simp)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩)

def explicitHubs (a b : V) : Finset (Finset V) := {∅,{a},{b},{a,b}}

theorem explicitHubs_eq (a b : V) : explicitHubs a b = ({a,b} : Finset V).powerset := by
  ext H
  simp only [explicitHubs,Finset.mem_insert,Finset.mem_singleton,Finset.mem_powerset]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · intro hH
    by_cases ha : a ∈ H
    · by_cases hb : b ∈ H
      · right; right; right
        exact Finset.Subset.antisymm hH
          (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
      · right; left
        apply Finset.Subset.antisymm
        · intro v hv
          have he := hH hv
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · simp
          · exact (hb hv).elim
        · simpa using ha
    · by_cases hb : b ∈ H
      · right; right; left
        apply Finset.Subset.antisymm
        · intro v hv
          have he := hH hv
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (ha hv).elim
          · simp
        · simpa using hb
      · left
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have he := hH hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha hv
        · exact hb hv

def explicitCandidates (a b : V) (L : Finset V) (p : V) (t : Bool) : Finset (Finset V) :=
  ((explicitHubs a b ×ˢ explicitSmallLeaves L).image
    (fun q => q.1 ∪ q.2 ∪ parentSet p t)).filter (fun S => decide (p ∈ S) = t)

theorem explicitCandidates_eq (a b : V) (L : Finset V) (p : V) (t : Bool) :
    explicitCandidates a b L p t = candidates a b L p t := by
  rw [explicitCandidates,explicitHubs_eq,explicitSmallLeaves_eq]
  rfl

omit [DecidableEq V] in
/-- Before deduplication, the leaf generator produces exactly one empty
choice, m singleton choices and m² ordered-pair choices. -/
theorem generated_leaf_choices (L : Finset V) :
    1 + L.card + (L ×ˢ L).card = 1 + L.card + L.card ^ 2 := by
  rw [Finset.card_product,pow_two]

theorem explicitCandidates_card (a b : V) (L : Finset V) (p : V) (t : Bool) :
    (explicitCandidates a b L p t).card ≤ 4 * (1 + L.card + L.card.choose 2) := by
  rw [explicitCandidates_eq]
  exact candidates_card a b L p t

end UnifiedPSD.BookCandidateEnumeration
