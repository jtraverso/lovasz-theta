import RankTwoBlockClassification
import GraphBookRetention
import GraphLocalityTheorems

/-! # Corollary 4.9, assembled on the graph's actual canonical blocks -/

namespace UnifiedPSD.RankTwoBlockRetention

open RankTwoGraphStructure FiniteBlockDecomposition GraphPoweredRetention
  GraphPairCapacity GraphLocalityTheorems

noncomputable section

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem kappa_pair_block (S : Finset V) (hS : Irreducible G S) (hc : S.card = 2)
    (r : ℝ) (hr : 0 ≤ r) : kappa (G.induce (S : Set V)) r = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have hadj : G.Adj a b := (pair_irreducible_iff_adj hab).mp hS
  have hclique : G.IsClique (({a, b} : Finset V) : Set V) := by
    simpa only [Finset.coe_pair] using (SimpleGraph.isClique_pair.mpr (fun _ => hadj))
  let e : ({a, b} : Finset V) ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hab])
  let iso : (⊤ : SimpleGraph ({a, b} : Finset V)) ≃g (⊤ : SimpleGraph (Fin 2)) := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      change e x ≠ e y ↔ x ≠ y
      exact not_congr e.injective.eq_iff
  }
  have htop : kappa (⊤ : SimpleGraph ({a, b} : Finset V)) r = 1 := by
    rw [kappa_of_iso iso]
    exact GraphBookRetention.kappa_K2 r hr
  simpa only [G.induce_eq_top.mpr hclique] using htop

omit [Fintype V] in
theorem irreducible_kappa (S : Finset V) (hS : Irreducible G S) (hc : 2 ≤ S.card)
    (htri : (G.induce (S : Set V)).CliqueFree 3)
    (hnu : matchingNumber (G.induce (S : Set V)) ≤ 2) (r : ℝ) (hr : 2 ≤ r) :
    kappa (G.induce (S : Set V)) r =
      if HasWidthTwoModel (G.induce (S : Set V)) then kappa (SimpleGraph.cycleGraph 4) r else 1 := by
  classical
  split_ifs with hmodel
  · exact kappa_of_widthTwoModel hmodel r hr
  · by_cases htwo : S.card = 2
    · exact kappa_pair_block G S hS htwo r (by linarith)
    · have hthree : 3 ≤ S.card := by omega
      rcases irreducible_classify_models S hS hthree htri hnu with hp | hw
      · obtain ⟨iso⟩ := hp
        rw [← kappa_of_iso iso]
        exact GraphPentagon.kappa_cycleGraph_five r hr
      · exact False.elim (hmodel hw)

/-- Every block in the stated class is either a bridge, a pentagon, or a
complete bipartite graph with two hubs and at least two leaves. -/
theorem block_classification
    (htri : ∀ B ∈ blocks G Finset.univ, (G.induce (B : Set V)).CliqueFree 3)
    (hnu : ∀ B ∈ blocks G Finset.univ, matchingNumber (G.induce (B : Set V)) ≤ 2)
    (B : Finset V) (hB : B ∈ blocks G Finset.univ) :
    B.card = 2 ∨ Nonempty (SimpleGraph.cycleGraph 5 ≃g G.induce (B : Set V)) ∨
      HasWidthTwoModel (G.induce (B : Set V)) := by
  have hb := mem_blocks_iff.mp hB
  have hc2 := hb.2.1
  by_cases hc : B.card = 2
  · exact Or.inl hc
  · exact Or.inr (irreducible_classify_models B hb.2.2.1 (by omega) (htri B hB) (hnu B hB))

/-- Corollary 4.9 for all finite graphs, including the empty-block case.
The condition in the first branch is an actual graph isomorphism to K₂,m. -/
theorem kappa_blocks_matching_two
    (htri : ∀ B ∈ blocks G Finset.univ, (G.induce (B : Set V)).CliqueFree 3)
    (hnu : ∀ B ∈ blocks G Finset.univ, matchingNumber (G.induce (B : Set V)) ≤ 2)
    (r : ℝ) (hr : 2 ≤ r) :
    kappa G r =
      if ∃ B ∈ blocks G Finset.univ, HasWidthTwoModel (G.induce (B : Set V))
      then kappa (SimpleGraph.cycleGraph 4) r else 1 := by
  classical
  have hlocal (B : Finset V) (hB : B ∈ blocks G Finset.univ) :=
    irreducible_kappa G B (mem_blocks_iff.mp hB).2.2.1 (mem_blocks_iff.mp hB).2.1
      (htri B hB) (hnu B hB) r hr
  split_ifs with hex
  · obtain ⟨B, hB, hmodel⟩ := hex
    rw [kappa_eq_min_induced_blocks G r hr ⟨B, hB⟩]
    apply le_antisymm
    · have hh := Finset.inf'_le (fun B : Finset V => kappa (G.induce (B : Set V)) r) hB
      simpa only [hlocal B hB, ite_eq_left hmodel] using hh
    · apply Finset.le_inf'
      intro C hC
      rw [hlocal C hC]
      split_ifs
      · exact le_rfl
      · exact kappa_le_one (SimpleGraph.cycleGraph 4) r
  · rcases (blocks G Finset.univ).eq_empty_or_nonempty with he | hne
    · exact GraphBlockLocality.kappa_eq_one_of_no_blocks G r he
    · rw [kappa_eq_min_induced_blocks G r hr hne]
      apply le_antisymm
      · obtain ⟨B, hB⟩ := hne
        exact (Finset.inf'_le _ hB).trans (kappa_le_one (G.induce (B : Set V)) r)
      · apply Finset.le_inf'
        intro B hB
        rw [hlocal B hB, ite_eq_right (fun hh => hex ⟨B, hB, hh⟩)]

end

end UnifiedPSD.RankTwoBlockRetention
