import TriangleCycleConnectivity
import RankTwoGraphStructure
import GraphBookTriangleDP
import GraphRationalityInduced

/-! Every proper induced subgraph of the universal triangle-on-cycle family
has only triangle-free blocks or the single distinguished triangular block. -/

namespace UnifiedPSD.TriangleCycleFamily

open FiniteBlockDecomposition ChordalBookStructure GraphBlockGraphs
open GraphRationality GraphBookTriangleDP

variable {k : ℕ}

def TwoNeighbors (S : Finset (Option (Fin k))) : Prop :=
  ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (graph k).Adj v a ∧ (graph k).Adj v b

theorem irreducible_twoNeighbors {S : Finset (Option (Fin k))}
    (hS : Irreducible (graph k) S) (hc : 3 ≤ S.card) : TwoNeighbors S := by
  intro v hv
  obtain ⟨a,b,hab,hva,hvb⟩ := RankTwoGraphStructure.irreducible_two_neighbors S hS hc ⟨v,hv⟩
  exact ⟨a.val,a.property,b.val,b.property,fun he => hab (Subtype.ext he),hva,hvb⟩

theorem interior_degree_le_two (hk : 4 ≤ k) (i : Fin k) (hi : 2 ≤ i.val) :
    (graph k).degree (some i) ≤ 2 := by
  have hs : (graph k).neighborFinset (some i) ⊆
      ((SimpleGraph.cycleGraph k).neighborFinset i).image some := by
    intro v hv
    cases v with
    | none =>
      have hh : i.val = 0 ∨ i.val = 1 := by
        simpa only [SimpleGraph.mem_neighborFinset,adj_to_apex] using hv
      omega
    | some j =>
      exact Finset.mem_image.mpr ⟨j,
        by simpa only [SimpleGraph.mem_neighborFinset,adj_some] using hv,rfl⟩
  have hc : ((SimpleGraph.cycleGraph k).neighborFinset i).card ≤ 2 := by
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => rw [SimpleGraph.cycleGraph_neighborFinset]; exact Finset.card_le_two
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans hc)

theorem interior_closed (hk : 4 ≤ k) {S : Finset (Option (Fin k))}
    (hS : TwoNeighbors S) (i : Fin k) (hi : 2 ≤ i.val) (him : some i ∈ S)
    {v : Option (Fin k)} (hiv : (graph k).Adj (some i) v) : v ∈ S := by
  obtain ⟨a,ha,b,hb,hab,hia,hib⟩ := hS (some i) him
  by_contra hv
  have hva : v ≠ a := fun h => hv (h.symm ▸ ha)
  have hvb : v ≠ b := fun h => hv (h.symm ▸ hb)
  have hsub : {a,b,v} ⊆ (graph k).neighborFinset (some i) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    simp only [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a,b,v} : Finset (Option (Fin k))).card = 3 := by
    simp [hab,hva.symm,hvb.symm]
  have hh := Finset.card_le_card hsub
  have hd := interior_degree_le_two hk i hi
  change ((graph k).neighborFinset (some i)).card ≤ 2 at hd
  omega

theorem long_vertices_fill (hk : 4 ≤ k) {S : Finset (Option (Fin k))}
    (hS : TwoNeighbors S) (i : Fin k) (hi : 2 ≤ i.val) (him : some i ∈ S)
    (j : Fin k) (hj : 2 ≤ j.val) : some j ∈ S := by
  rcases le_total i.val j.val with hij | hji
  · have forward : ∀ (m : ℕ), i.val ≤ m → ∀ hm : m < k, some (⟨m,hm⟩ : Fin k) ∈ S := by
      intro m him'
      induction m,him' using Nat.le_induction with
      | base => intro hm; exact him
      | succ m him' ih =>
        intro hm
        apply interior_closed hk hS (⟨m,by omega⟩ : Fin k) (by dsimp only; omega) (ih (by omega))
        rw [adj_some,cycle_adj_iff hk]
        exact Or.inl rfl
    exact forward j.val hij j.isLt
  · have hbase : ∀ hm : i.val < k, 2 ≤ i.val → some (⟨i.val,hm⟩ : Fin k) ∈ S :=
      fun _ _ => him
    have hdown := Nat.decreasingInduction' (m := j.val) (n := i.val)
      (P := fun m => ∀ hm : m < k, 2 ≤ m → some (⟨m,hm⟩ : Fin k) ∈ S)
      (fun m hmi hjm ih hm htwo => by
        apply interior_closed hk hS (⟨m+1,by omega⟩ : Fin k) (by dsimp only; omega)
          (ih (by omega) (by omega))
        rw [adj_some,cycle_adj_iff hk]
        exact Or.inr (Or.inl rfl)) hji hbase
    exact hdown j.isLt hj

theorem ring_subset_of_interior (hk : 4 ≤ k) {S : Finset (Option (Fin k))}
    (hS : TwoNeighbors S) (i : Fin k) (hi : 2 ≤ i.val) (him : some i ∈ S) :
    ring k ⊆ S := by
  let two : Fin k := ⟨2,by omega⟩
  let last : Fin k := ⟨k-1,by omega⟩
  have htwo : some two ∈ S := long_vertices_fill hk hS i hi him two (by dsimp [two]; omega)
  have hlast : some last ∈ S := long_vertices_fill hk hS i hi him last (by dsimp [last]; omega)
  have hone : some (one hk) ∈ S := by
    apply interior_closed hk hS two (by dsimp [two]; omega) htwo
    rw [adj_some,cycle_adj_iff hk]
    exact Or.inr (Or.inl rfl)
  have hzero : some (zero hk) ∈ S := by
    apply interior_closed hk hS last (by dsimp [last]; omega) hlast
    rw [adj_some,cycle_adj_iff hk]
    exact Or.inr (Or.inr (Or.inr ⟨rfl,by dsimp [last]; omega⟩))
  intro v hv
  cases v with
  | none => exact (apex_notMem_ring hv).elim
  | some j =>
    by_cases hj : 2 ≤ j.val
    · exact long_vertices_fill hk hS i hi him j hj
    · have he : j = zero hk ∨ j = one hk := by
        simp only [Fin.ext_iff,zero,one]
        omega
      rcases he with rfl | rfl
      · exact hzero
      · exact hone

theorem proper_twoNeighbors_apex_subset_core (hk : 4 ≤ k)
    {S : Finset (Option (Fin k))} (hproper : S ≠ Finset.univ)
    (hS : TwoNeighbors S) (ha : none ∈ S) : S ⊆ core k := by
  intro v hv
  cases v with
  | none => exact apex_mem_core k
  | some i =>
    apply (some_mem_core i).mpr
    by_contra hi
    have hr := ring_subset_of_interior hk hS i (by omega) hv
    apply hproper
    apply Finset.eq_univ_of_forall
    intro u
    cases u with
    | none => exact ha
    | some j => exact hr (some_mem_ring j)

theorem triangle_set_eq_core (hk : 4 ≤ k) (a b c : Option (Fin k))
    (hab : (graph k).Adj a b) (hac : (graph k).Adj a c) (hbc : (graph k).Adj b c) :
    ({a,b,c} : Finset (Option (Fin k))) = core k := by
  have hm := triangle_vertices_mem_core hk a b c hab hac hbc
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact hm
  · rw [core_card hk]
    simp [hab.ne,hac.ne,hbc.ne]

theorem proper_twoNeighbors_triangle (hk : 4 ≤ k)
    {S : Finset (Option (Fin k))} (hproper : S ≠ Finset.univ)
    (hS : TwoNeighbors S) {a b c : Option (Fin k)}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : (graph k).Adj a b) (hac : (graph k).Adj a c) (hbc : (graph k).Adj b c) :
    S = core k := by
  have hcore : core k ⊆ S := by
    rw [←triangle_set_eq_core hk a b c hab hac hbc]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  exact Finset.Subset.antisymm
    (proper_twoNeighbors_apex_subset_core hk hproper hS (hcore (apex_mem_core k))) hcore

theorem proper_block_cases (hk : 4 ≤ k) (S : Finset (Option (Fin k)))
    (hS : S ≠ Finset.univ) (B : Finset (Option (Fin k))) (hB : B ∈ blocks (graph k) S) :
    B = core k ∨ (blockGraph (graph k) B).CliqueFree 3 := by
  classical
  by_cases ht : (blockGraph (graph k) B).CliqueFree 3
  · exact Or.inr ht
  · left
    obtain ⟨T,hT⟩ := Classical.not_forall.mp ht
    have hT' : (blockGraph (graph k) B).IsNClique 3 T := by simpa using hT
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := (blockGraph (graph k) B).is3Clique_iff.mp hT'
    have hBb := mem_blocks_iff.mp hB
    have hproper : B ≠ Finset.univ := fun he =>
      hS (Finset.Subset.antisymm (Finset.subset_univ S) (he ▸ hBb.1))
    have hcard : 3 ≤ B.card := by
      have hsub : {a,b,c} ⊆ B := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨hab.2.1,hab.2.2,hac.2.2⟩
      have hh := Finset.card_le_card hsub
      simpa [hab.1.ne,hac.1.ne,hbc.1.ne] using hh
    exact proper_twoNeighbors_triangle hk hproper
      (irreducible_twoNeighbors hBb.2.2.1 hcard)
      hab.2.1 hab.2.2 hac.2.2 hab.1 hac.1 hbc.1

theorem proper_blockGraph_positive (hk : 4 ≤ k) (S : Finset (Option (Fin k)))
    (hS : S ≠ Finset.univ) : BookOrTriangleFreeBlocks (blockGraph (graph k) S) := by
  classical
  intro B hB
  by_cases ht : (blockGraph (blockGraph (graph k) S) B).CliqueFree 3
  · exact Or.inr ht
  · left
    obtain ⟨T,hT⟩ := Classical.not_forall.mp ht
    have hT' : (blockGraph (blockGraph (graph k) S) B).IsNClique 3 T := by simpa using hT
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := (blockGraph (blockGraph (graph k) S) B).is3Clique_iff.mp hT'
    have hBb := mem_blocks_iff.mp hB
    have hcard : 3 ≤ B.card := by
      have hsub : {a,b,c} ⊆ B := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨hab.2.1,hab.2.2,hac.2.2⟩
      have hh := Finset.card_le_card hsub
      simpa [hab.ne,hac.ne,hbc.ne] using hh
    have hBS : B ⊆ S := by
      intro v hv
      obtain ⟨a',b',_,hva,_⟩ := RankTwoGraphStructure.irreducible_two_neighbors
        B hBb.2.2.1 hcard ⟨v,hv⟩
      exact hva.2.1
    have hproper : B ≠ Finset.univ := fun he =>
      hS (Finset.Subset.antisymm (Finset.subset_univ S) (he ▸ hBS))
    have hBg : Irreducible (graph k) B := hBb.2.2.1.mono (blockGraph_le _ _)
    have he := proper_twoNeighbors_triangle hk hproper (irreducible_twoNeighbors hBg hcard)
      hab.2.1 hab.2.2 hac.2.2 hab.1.1 hac.1.1 hbc.1.1
    refine ⟨some (zero hk),some (one hk),?_⟩
    have hb : BookOn (graph k) B (some (zero hk)) (some (one hk)) := he.symm ▸ core_book hk
    refine ⟨hb.first_mem,hb.second_mem,hb.hubs_ne,?_⟩
    intro u hu v hv
    change (graph k).Adj u v ∧ u ∈ S ∧ v ∈ S ↔ _
    rw [and_iff_left ⟨hBS hu,hBS hv⟩]
    exact hb.adj_iff u hu v hv

theorem proper_induced_universallyRational (hk : 4 ≤ k)
    (S : Finset (Option (Fin k))) (hS : S ≠ Finset.univ) :
    UniversallyRational ((graph k).induce (S : Set (Option (Fin k)))) := by
  apply (GraphRationalityInduced.universallyRational_blockGraph_iff_induce (graph k) S).mp
  exact universallyRational_positive_class _ (proper_blockGraph_positive hk S hS)

end UnifiedPSD.TriangleCycleFamily
