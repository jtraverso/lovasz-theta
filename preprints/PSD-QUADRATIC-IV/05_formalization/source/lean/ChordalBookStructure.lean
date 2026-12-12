import ChordalForbidden
import BookStructure

/-!
# The finite chordal K4/gem-free block structure

Dirac's theorem is applied to the usual chordal predicate. Each nontrivial
irreducible induced set is shown to be a book by deletion of a simplicial
vertex, followed by an explicit five-vertex obstruction when a page would
be attached away from the central edge.
-/

namespace UnifiedPSD.ChordalBookStructure

open FiniteBlockDecomposition ChordalSeparators ChordalForbidden

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Adding a new page along the central edge preserves the book. -/
theorem BookOn.extend {S : Finset V} {v a b : V}
    (h : BookOn G (S.erase v) a b) (_hv : v ∈ S)
    (hn : ∀ w ∈ S, G.Adj v w ↔ w = a ∨ w = b) : BookOn G S a b := by
  have ha := Finset.mem_of_mem_erase h.first_mem
  have hb := Finset.mem_of_mem_erase h.second_mem
  have hva : v ≠ a := (Finset.mem_erase.mp h.first_mem).1.symm
  have hvb : v ≠ b := (Finset.mem_erase.mp h.second_mem).1.symm
  refine ⟨ha,hb,h.hubs_ne,?_⟩
  intro u hu w hw
  by_cases huv : u = v
  · subst u
    rw [hn w hw]
    constructor
    · intro hh
      refine ⟨?_, by tauto⟩
      rcases hh with rfl | rfl
      · exact hva
      · exact hvb
    · intro hh
      exact hh.2.resolve_left hva |>.resolve_left hvb
  · by_cases hwv : w = v
    · subst w
      rw [G.adj_comm, hn u hu]
      constructor
      · intro hh
        refine ⟨huv, ?_⟩
        tauto
      · intro hh
        rcases hh.2 with hh | hh | hh | hh
        · exact Or.inl hh
        · exact Or.inr hh
        · exact (hva hh).elim
        · exact (hvb hh).elim
    · exact h.adj_iff u (Finset.mem_erase.mpr ⟨huv,hu⟩)
        w (Finset.mem_erase.mpr ⟨hwv,hw⟩)

omit [DecidableEq V] in
/-- A book with at most one page may be recentered at any of its edges. -/
theorem BookOn.recenter {T : Finset V} {a d b : V}
    (h : BookOn G T a d) (hb : b ∈ T) (hab : a ≠ b)
    (hcover : ∀ w ∈ T, w = a ∨ w = d ∨ w = b) : BookOn G T a b := by
  refine ⟨h.first_mem,hb,hab,?_⟩
  intro u hu w hw
  rw [h.adj_iff u hu w hw]
  have hu' := hcover u hu
  have hw' := hcover w hw
  constructor
  · rintro ⟨hne,hadj⟩
    refine ⟨hne,?_⟩
    rcases hu' with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hw' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro ⟨hne,hadj⟩
    refine ⟨hne,?_⟩
    rcases hu' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hw' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hne rfl).elim

/-- An attachment away from the central edge either permits recentering
of a triangle or exhibits an induced gem. -/
theorem extend_at_first {S : Finset V} {v a d b : V}
    (h : BookOn G (S.erase v) a d) (hv : v ∈ S)
    (hb : b ∈ S.erase v) (hab : a ≠ b)
    (hn : ∀ w ∈ S, G.Adj v w ↔ w = a ∨ w = b)
    (hG : NoGem G) : ∃ x y, BookOn G S x y := by
  by_cases hbd : b = d
  · subst b
    exact ⟨a,d,h.extend hv hn⟩
  · have hcover : ∀ w ∈ S.erase v, w = a ∨ w = d ∨ w = b := by
      intro w hw
      by_contra hncover
      have hwa : w ≠ a := fun he => hncover (Or.inl he)
      have hwd : w ≠ d := fun he => hncover (Or.inr (Or.inl he))
      have hwb : w ≠ b := fun he => hncover (Or.inr (Or.inr he))
      have hav : a ≠ v := (Finset.mem_erase.mp h.first_mem).1
      have hdv : d ≠ v := (Finset.mem_erase.mp h.second_mem).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hva : G.Adj v a := (hn a (Finset.mem_of_mem_erase h.first_mem)).mpr (Or.inl rfl)
      have hvb : G.Adj v b := (hn b (Finset.mem_of_mem_erase hb)).mpr (Or.inr rfl)
      have hvd : ¬ G.Adj v d := by
        rw [hn d (Finset.mem_of_mem_erase h.second_mem)]
        exact not_or.mpr ⟨h.hubs_ne.symm,(Ne.symm hbd)⟩
      have hvw : ¬ G.Adj v w := by
        rw [hn w (Finset.mem_of_mem_erase hw)]
        exact not_or.mpr ⟨hwa,hwb⟩
      have hbw : ¬ G.Adj b w := by
        rw [h.adj_iff b hb w hw]
        rintro ⟨_,hh⟩
        exact (not_or.mpr ⟨hab.symm,not_or.mpr ⟨hbd,not_or.mpr ⟨hwa,hwd⟩⟩⟩) hh
      exact hG (hasGem_of_pattern hav hab h.hubs_ne hwa.symm
        hbv.symm hdv.symm hwv.symm hbd hwb.symm hwd.symm
        hva.symm (h.first_adj hb hab) h.hubs_adj (h.first_adj hw hwa.symm)
        hvb (h.swap.first_adj hb (Ne.symm hbd)).symm (h.swap.first_adj hw hwd.symm)
        hvd hvw hbw)
    exact ⟨a,b,(h.recenter hb hab hcover).extend hv hn⟩

theorem bookOn_pair {a b : V} (hab : a ≠ b) (hadj : G.Adj a b) :
    BookOn G {a,b} a b := by
  refine ⟨by simp, by simp, hab, ?_⟩
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [hab,hab.symm,hadj,hadj.symm]

/-- Every nontrivial irreducible induced subgraph of a chordal graph
without induced K4 or gem is a book. -/
theorem irreducible_isBook (hch : G.IsChordal) (hK : NoK4 G) (hGem : NoGem G)
    (S : Finset V) (hS : Irreducible G S) (hcard : 2 ≤ S.card) :
    ∃ a b, BookOn G S a b := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases htwo : S.card = 2
    · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp htwo
      exact ⟨a,b,bookOn_pair hab ((pair_irreducible_iff_adj hab).mp hS)⟩
    · have hthree : 3 ≤ S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let : Nonempty {v // v ∈ (S : Set V)} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
      obtain ⟨v,hsimp⟩ := (hch.induce (S : Set V)).exists_isSimplicial
      have hs : ∀ a ∈ S, ∀ b ∈ S, G.Adj v.val a → G.Adj v.val b → a ≠ b → G.Adj a b := by
        intro a ha b hb hva hvb hab
        exact hsimp (x := ⟨a,ha⟩) hva (y := ⟨b,hb⟩) hvb
          (fun he => hab (congrArg Subtype.val he))
      have hnc : (S.filter (G.Adj v.val)).card = 2 := le_antisymm
        (neighbors_card_le_two hK S v.val hs) (two_le_neighbors hS hthree v.property)
      obtain ⟨a,b,hab,hN⟩ := Finset.card_eq_two.mp hnc
      have haN : a ∈ S.filter (G.Adj v.val) := by rw [hN]; simp
      have hbN : b ∈ S.filter (G.Adj v.val) := by rw [hN]; simp
      have ha := Finset.mem_filter.mp haN
      have hb := Finset.mem_filter.mp hbN
      have haT : a ∈ S.erase v.val := Finset.mem_erase.mpr ⟨ha.2.ne.symm,ha.1⟩
      have hbT : b ∈ S.erase v.val := Finset.mem_erase.mpr ⟨hb.2.ne.symm,hb.1⟩
      have hn : ∀ w ∈ S, G.Adj v.val w ↔ w = a ∨ w = b := by
        intro w hw
        have hh : (w ∈ S.filter (G.Adj v.val)) ↔ w = a ∨ w = b := by
          rw [hN]; simp
        simpa [Finset.mem_filter,hw] using hh
      have hT := irreducible_erase_simplicial hS v.property hs
      have hTc : 2 ≤ (S.erase v.val).card := by
        rw [Finset.card_erase_of_mem v.property]
        omega
      obtain ⟨c,d,hbook⟩ := ih (S.erase v.val) (Finset.erase_ssubset v.property) hT hTc
      have habadj := hs a ha.1 b hb.1 ha.2 hb.2 hab
      have hh := ((hbook.adj_iff a haT b hbT).mp habadj).2
      have hn' : ∀ w ∈ S, G.Adj v.val w ↔ w = b ∨ w = a := by
        intro w hw
        rw [hn w hw, or_comm]
      rcases hh with hh | hh | hh | hh
      · subst c
        exact extend_at_first hbook v.property hbT hab hn hGem
      · subst d
        exact extend_at_first hbook.swap v.property hbT hab hn hGem
      · subst c
        exact extend_at_first hbook v.property haT hab.symm hn' hGem
      · subst d
        exact extend_at_first hbook.swap v.property haT hab.symm hn' hGem

end UnifiedPSD.ChordalBookStructure
