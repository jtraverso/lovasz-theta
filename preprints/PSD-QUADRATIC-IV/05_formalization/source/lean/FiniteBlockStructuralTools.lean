import FiniteBlockConnectivity
import BookStructure

/-! Elementary separator lemmas used by the universal example families. -/

namespace UnifiedPSD.FiniteBlockDecomposition

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}

def Separation.swap {S : Finset V} (cut : Separation G S) : Separation G S where
  left := cut.right
  right := cut.left
  left_strict := cut.right_strict
  right_strict := cut.left_strict
  union_eq := by rw [Finset.union_comm]; exact cut.union_eq
  inter_small := by rw [Finset.inter_comm]; exact cut.inter_small
  no_cross := by
    intro u hu hun v hv hvn hadj
    exact cut.no_cross v hv hvn u hu hun hadj.symm

theorem Irreducible.mono {S : Finset V} (hS : Irreducible G S) (hGH : G ≤ H) :
    Irreducible H S := by
  rintro ⟨cut⟩
  exact hS ⟨{
    left := cut.left
    right := cut.right
    left_strict := cut.left_strict
    right_strict := cut.right_strict
    union_eq := cut.union_eq
    inter_small := cut.inter_small
    no_cross := fun u hu hun v hv hvn hadj => cut.no_cross u hu hun v hv hvn (hGH hadj)
  }⟩

theorem Irreducible.union_of_inter_card_ge_two {S T : Finset V}
    (hS : Irreducible G S) (hT : Irreducible G T) (hst : 2 ≤ (S ∩ T).card) :
    Irreducible G (S ∪ T) := by
  rintro ⟨cut⟩
  have hs := irreducible_subset_side cut hS Finset.subset_union_left
  have ht := irreducible_subset_side cut hT Finset.subset_union_right
  have hcross (hSL : S ⊆ cut.left) (hTR : T ⊆ cut.right) : False := by
    have hsub : S ∩ T ⊆ cut.left ∩ cut.right := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hSL (Finset.mem_inter.mp hx).1,
        hTR (Finset.mem_inter.mp hx).2⟩
    have hh := (Finset.card_le_card hsub).trans cut.inter_small
    omega
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact cut.left_strict.2 (Finset.union_subset hs ht)
  · exact hcross hs ht
  · have hsub : S ∩ T ⊆ cut.left ∩ cut.right := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨ht (Finset.mem_inter.mp hx).2,
        hs (Finset.mem_inter.mp hx).1⟩
    have hh := (Finset.card_le_card hsub).trans cut.inter_small
    omega
  · exact cut.right_strict.2 (Finset.union_subset hs ht)

theorem irreducible_of_all_adj {S : Finset V}
    (hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : Irreducible G S := by
  rintro ⟨cut⟩
  obtain ⟨u,hu,hur⟩ := Finset.not_subset.mp cut.right_strict.2
  obtain ⟨v,hv,hvl⟩ := Finset.not_subset.mp cut.left_strict.2
  have hul := (cut.mem_left_or_right hu).resolve_right hur
  have hvr := (cut.mem_left_or_right hv).resolve_left hvl
  exact cut.no_cross u hul hur v hvr hvl (hadj u hu v hv (fun h => hvl (h ▸ hul)))

theorem blocks_eq_singleton_of_irreducible {S : Finset V}
    (hS : Irreducible G S) (hcard : 2 ≤ S.card) : blocks G S = {S} := by
  ext B
  rw [mem_blocks_iff,Finset.mem_singleton]
  constructor
  · intro hB
    exact (hB.2.2.2 S hB.1 (Finset.Subset.refl _) hS).symm
  · rintro rfl
    exact ⟨Finset.Subset.refl _,hcard,hS,fun T hST hTS _ => Finset.Subset.antisymm hTS hST⟩

end UnifiedPSD.FiniteBlockDecomposition

namespace UnifiedPSD.ChordalBookStructure

open FiniteBlockDecomposition

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem BookOn.irreducible {S : Finset V} {a b : V} (h : BookOn G S a b) :
    Irreducible G S := by
  rintro ⟨cut⟩
  have side_false (sep : Separation G S) (ha : a ∈ sep.left) (hb : b ∈ sep.left) : False := by
    obtain ⟨v,hv,hvl⟩ := Finset.not_subset.mp sep.left_strict.2
    have hvr := (sep.mem_left_or_right hv).resolve_left hvl
    have hav : a ≠ v := fun he => hvl (he ▸ ha)
    have hbv : b ≠ v := fun he => hvl (he ▸ hb)
    have har : a ∈ sep.right := by
      by_contra hn
      exact sep.no_cross a ha hn v hvr hvl (h.first_adj hv hav)
    have hbr : b ∈ sep.right := by
      by_contra hn
      exact sep.no_cross b hb hn v hvr hvl (h.swap.first_adj hv hbv)
    exact h.hubs_ne ((Finset.card_le_one.mp sep.inter_small) a
      (Finset.mem_inter.mpr ⟨ha,har⟩) b (Finset.mem_inter.mpr ⟨hb,hbr⟩))
  rcases cut.edge_side h.first_mem h.second_mem h.hubs_adj with hl | hr
  · exact side_false cut hl.1 hl.2
  · exact side_false cut.swap hr.1 hr.2

end UnifiedPSD.ChordalBookStructure
