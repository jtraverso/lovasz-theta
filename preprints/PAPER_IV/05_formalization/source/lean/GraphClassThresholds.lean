import GraphExactFamilyThresholds
import RankTwoBlockRetention

/-!
# Forests and the universal triangle-free threshold

The universal quantifier ranges over every finite graph, represented on
`Fin n`; an isomorphism lemma below transports it to any finite vertex type.
The universal endpoint is attained and lies between the actual square
threshold and four.
-/

namespace UnifiedPSD.GraphClassThresholds

open GraphPoweredRetention GraphFullThreshold GraphExactFamilyThresholds
  FiniteBlockDecomposition RankTwoGraphStructure RankTwoBlockRetention
  GraphLocalityTheorems

noncomputable section
open scoped Classical ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem forest_blocks_card_two (hG : G.IsAcyclic) (B : Finset V)
    (hB : B ∈ blocks G Finset.univ) : B.card = 2 := by
  have hb := mem_blocks_iff.mp hB
  have hc2 : 2 ≤ B.card := hb.2.1
  by_contra hne
  have hc : 3 ≤ B.card := by omega
  have hconn := hb.2.2.1.connected (Finset.card_pos.mp (by omega : 0 < B.card))
  obtain ⟨n, hn, hf⟩ := exists_cycle_of_two_neighbors hconn
    (irreducible_two_neighbors B hb.2.2.1 hc)
  exact (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp (hG.induce (B : Set V)) n hn) hf

/-- Forests have full retention throughout the paper's exponent domain. -/
theorem forest_kappa (hG : G.IsAcyclic) (r : ℝ) (hr : 2 ≤ r) : kappa G r = 1 := by
  rcases (blocks G Finset.univ).eq_empty_or_nonempty with he | hne
  · exact GraphBlockLocality.kappa_eq_one_of_no_blocks G r he
  · rw [kappa_eq_min_induced_blocks G r hr hne]
    apply le_antisymm
    · obtain ⟨B, hB⟩ := hne
      exact (Finset.inf'_le (fun B : Finset V => kappa (G.induce (B : Set V)) r) hB).trans
        (kappa_le_one (G.induce (B : Set V)) r)
    · apply Finset.le_inf'
      intro B hB
      rw [kappa_pair_block G B (mem_blocks_iff.mp hB).2.2.1
        (forest_blocks_card_two G hG B hB) r (by linarith)]

theorem forest_threshold (hG : G.IsAcyclic) : fullRetentionThreshold G = 2 := by
  have hl : IsLeast (fullRetentionExponents G) (2 : ℝ) :=
    ⟨⟨le_rfl, forest_kappa G hG 2 le_rfl⟩, fun _ hr => hr.1⟩
  simpa using threshold_eq_of_isLeast G hl

/-- All finite triangle-free graphs must have full retention at the same
exponent. Vertex labels impose no restriction, as proved below. -/
def universalExponents : Set ℝ :=
  {r | 2 ≤ r ∧ ∀ n (H : SimpleGraph (Fin n)), H.CliqueFree 3 → kappa H r = 1}

def universalThreshold : ℝ≥0∞ := sInf (ENNReal.ofReal '' universalExponents)

theorem universalExponents_all_finite {r : ℝ} (hr : r ∈ universalExponents)
    (hG : G.CliqueFree 3) : kappa G r = 1 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  let iso : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hH : H.CliqueFree 3 := by
    intro T hT
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := H.is3Clique_iff.mp hT
    exact triangle_false hG (iso.map_rel_iff.mpr hab) (iso.map_rel_iff.mpr hac)
      (iso.map_rel_iff.mpr hbc)
  rw [← kappa_of_iso iso]
  exact hr.2 _ H hH

theorem universalExponents_closed : IsClosed universalExponents := by
  have he : universalExponents =
      ⋂ n, ⋂ H : SimpleGraph (Fin n), ⋂ (_ : H.CliqueFree 3), fullRetentionExponents H := by
    ext r
    simp only [Set.mem_iInter]
    constructor
    · intro hr n H hH
      exact ⟨hr.1, hr.2 n H hH⟩
    · intro hr
      refine ⟨(hr 0 ⊥ (SimpleGraph.cliqueFree_of_card_lt (by simp))).1, ?_⟩
      intro n H hH
      exact (hr n H hH).2
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun H =>
    isClosed_iInter fun _ => isClosed_fullRetentionExponents H

theorem four_mem_universalExponents : (4 : ℝ) ∈ universalExponents := by
  refine ⟨by norm_num, ?_⟩
  intro n H hH
  exact triangleFree_kappa_eq_one H hH le_rfl

theorem universalExponents_mono {r s : ℝ} (hr : r ∈ universalExponents) (hrs : r ≤ s) :
    s ∈ universalExponents := by
  refine ⟨hr.1.trans hrs, ?_⟩
  intro n H hH
  exact (fullRetentionExponents_mono H ⟨hr.1, hr.2 n H hH⟩ hrs).2

/-- A single least exponent works for every finite triangle-free graph;
no graph-dependent compactness assumption is supplied. -/
theorem universal_threshold_attained :
    ∃ rₚ ∈ Set.Icc (2 : ℝ) 4, IsLeast universalExponents rₚ ∧
      universalThreshold = ENNReal.ofReal rₚ ∧ universalExponents = Set.Ici rₚ := by
  have hl : IsLeast universalExponents (sInf universalExponents) :=
    universalExponents_closed.isLeast_csInf ⟨4, four_mem_universalExponents⟩
      ⟨2, fun _ hr => hr.1⟩
  refine ⟨_, ⟨hl.1.1, hl.2 four_mem_universalExponents⟩, hl, ?_, ?_⟩
  · apply le_antisymm
    · exact sInf_le ⟨_, hl.1, rfl⟩
    · apply le_sInf
      rintro _ ⟨r, hr, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hl.2 hr)
  · ext r
    exact ⟨fun hr => hl.2 hr, fun hr => universalExponents_mono hl.1 hr⟩

theorem square_triangleFree : (SimpleGraph.cycleGraph 4).CliqueFree 3 := by
  rw [← GraphC4.square_eq_cycleGraph]
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := GraphC4.square.is3Clique_iff.mp hT
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [GraphC4.square]

/-- The interval stated in Section 7.2 uses the square's actual graph
threshold, rather than a separately defined scalar surrogate. -/
theorem universal_threshold_bounds :
    fullRetentionThreshold (SimpleGraph.cycleGraph 4) ≤ universalThreshold ∧
      universalThreshold ≤ 4 := by
  constructor
  · apply le_sInf
    rintro _ ⟨r, hr, rfl⟩
    have hk : kappa (SimpleGraph.cycleGraph 4) r = 1 := by
      convert hr.2 4 (SimpleGraph.cycleGraph 4) square_triangleFree using 1
      congr 1
    exact sInf_le ⟨r, ⟨hr.1, hk⟩, rfl⟩
  · exact le_trans (sInf_le ⟨4, four_mem_universalExponents, rfl⟩) (by norm_num)

/-- The infimum of common full-retention exponents is exactly the supremum
of the individual graph thresholds used to define `r_P` in the manuscript.
The supremum ranges over all finite triangle-free graphs, up to relabelling.
The proof uses the attained threshold of each graph; equality is not a
convention identifying two independently defined quantities. -/
theorem universal_threshold_eq_sup :
    universalThreshold =
      ⨆ n, ⨆ H : SimpleGraph (Fin n), ⨆ (_ : H.CliqueFree 3),
        fullRetentionThreshold H := by
  let S : ℝ≥0∞ :=
    ⨆ n, ⨆ H : SimpleGraph (Fin n), ⨆ (_ : H.CliqueFree 3),
      fullRetentionThreshold H
  have hbound : S ≤ 4 := by
    exact iSup_le fun n => iSup_le fun H => iSup_le fun hH =>
      (triangleFree_threshold_bounds H hH).2
  have hfinite : S ≠ ⊤ := ne_of_lt (hbound.trans_lt (by norm_num))
  have htwo : (2 : ℝ≥0∞) ≤ S := by
    let H : SimpleGraph (Fin 0) := ⊥
    have hH : H.CliqueFree 3 := SimpleGraph.cliqueFree_of_card_lt (by simp)
    exact (triangleFree_threshold_bounds H hH).1.trans
      (le_iSup_of_le 0 (le_iSup_of_le H (le_iSup_of_le hH le_rfl)))
  have hcommon : S.toReal ∈ universalExponents := by
    refine ⟨?_, ?_⟩
    · simpa using ENNReal.toReal_mono hfinite htwo
    · intro n H hH
      obtain ⟨r₀, hr₀, heq, hexponents, _⟩ := triangleFree_threshold_attained H hH
      have hthreshold : fullRetentionThreshold H ≤ S :=
        le_iSup_of_le n (le_iSup_of_le H (le_iSup_of_le hH le_rfl))
      have hrle : r₀ ≤ S.toReal := by
        have hm := ENNReal.toReal_mono hfinite hthreshold
        rw [heq, ENNReal.toReal_ofReal ((by norm_num : (0 : ℝ) ≤ 2).trans hr₀.1)] at hm
        exact hm
      have hm : S.toReal ∈ fullRetentionExponents H := by
        rw [hexponents]
        exact hrle
      exact hm.2
  change universalThreshold = S
  apply le_antisymm
  · have hm : universalThreshold ≤ ENNReal.ofReal S.toReal :=
      sInf_le ⟨S.toReal, hcommon, rfl⟩
    simpa only [ENNReal.ofReal_toReal hfinite] using hm
  · obtain ⟨rₚ, _, hleast, heq, _⟩ := universal_threshold_attained
    rw [heq]
    apply iSup_le
    intro n
    apply iSup_le
    intro H
    apply iSup_le
    intro hH
    exact sInf_le ⟨rₚ, ⟨hleast.1.1, hleast.1.2 n H hH⟩, rfl⟩

end
end UnifiedPSD.GraphClassThresholds
