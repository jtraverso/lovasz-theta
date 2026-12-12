import GraphFullThreshold
import GraphBlockLocality
import GraphBlockInduced

/-! # Exact block locality of the extended full-retention threshold -/

open scoped ENNReal

namespace UnifiedPSD.GraphThresholdLocality

open GraphPoweredRetention GraphFullThreshold GraphBlockLocality
open GraphBlockGraphs FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fullRetention_iff_blocks {r : ℝ} (hr : 2 ≤ r) :
    r ∈ fullRetentionExponents G ↔
      ∀ B ∈ blocks G Finset.univ, r ∈ fullRetentionExponents (blockGraph G B) := by
  constructor
  · intro h B hB
    refine ⟨hr, le_antisymm (kappa_le_one (blockGraph G B) r) ?_⟩
    exact (le_kappa_iff_blocks G r 1 hr zero_le_one le_rfl).mp (by rw [h.2]) B hB
  · intro h
    refine ⟨hr, le_antisymm (kappa_le_one G r) ?_⟩
    apply (le_kappa_iff_blocks G r 1 hr zero_le_one le_rfl).mpr
    intro B hB
    rw [(h B hB).2]

/-- Equation (5.3), including the stipulated value two for no blocks.
The block values are the extended infima of their matrix-defined laws. -/
theorem threshold_eq_max_blocks (hG : G.CliqueFree 3) :
    fullRetentionThreshold G =
      max 2 ((blocks G Finset.univ).sup
        (fun B => fullRetentionThreshold (blockGraph G B))) := by
  have hfree (B : Finset V) : (blockGraph G B).CliqueFree 3 :=
    SimpleGraph.CliqueFree.anti (blockGraph_le G B) hG
  have hg := isLeast_fullRetentionExponents G
    (triangleFree_fullRetentionExponents_nonempty G hG)
  have hb (B : Finset V) := isLeast_fullRetentionExponents (blockGraph G B)
    (triangleFree_fullRetentionExponents_nonempty (blockGraph G B) (hfree B))
  let f : Finset V → ℝ := fun B => sInf (fullRetentionExponents (blockGraph G B))
  apply le_antisymm
  · by_cases hne : (blocks G (Finset.univ : Finset V)).Nonempty
    · let x : ℝ := (blocks G Finset.univ).sup' hne f
      have hx₂ : 2 ≤ x := by
        obtain ⟨B, hB⟩ := hne
        exact (hb B).1.1.trans (Finset.le_sup' f hB)
      have hx : x ∈ fullRetentionExponents G := by
        apply (fullRetention_iff_blocks G hx₂).mpr
        intro B hB
        exact fullRetentionExponents_mono (blockGraph G B) (hb B).1
          (Finset.le_sup' f hB)
      rw [threshold_eq_ofReal_inf G hG]
      refine (ENNReal.ofReal_le_ofReal (hg.2 hx)).trans ?_
      obtain ⟨B, hB, heq⟩ := Finset.exists_mem_eq_sup' hne f
      change x = f B at heq
      rw [heq]
      have hf : ENNReal.ofReal (f B) = fullRetentionThreshold (blockGraph G B) :=
        (threshold_eq_ofReal_inf (blockGraph G B) (hfree B)).symm
      rw [hf]
      exact (Finset.le_sup (f := fun B => fullRetentionThreshold (blockGraph G B)) hB).trans
        (le_max_right _ _)
    · have hempty : blocks G (Finset.univ : Finset V) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have htwo : (2 : ℝ) ∈ fullRetentionExponents G :=
        ⟨le_rfl, kappa_eq_one_of_no_blocks G 2 hempty⟩
      rw [threshold_eq_ofReal_inf G hG]
      have hle : ENNReal.ofReal (sInf (fullRetentionExponents G)) ≤ 2 := by
        simpa using ENNReal.ofReal_le_ofReal (hg.2 htwo)
      exact hle.trans (le_max_left _ _)
  · apply max_le
    · exact (triangleFree_threshold_bounds G hG).1
    · apply Finset.sup_le
      intro B hB
      rw [threshold_eq_ofReal_inf G hG,
        threshold_eq_ofReal_inf (blockGraph G B) (hfree B)]
      apply ENNReal.ofReal_le_ofReal
      exact (hb B).2 ((fullRetention_iff_blocks G hg.1.1).mp hg.1 B hB)

theorem threshold_blockGraph_eq_induce (B : Finset V) :
    fullRetentionThreshold (blockGraph G B) =
      fullRetentionThreshold (G.induce (B : Set V)) := by
  unfold fullRetentionThreshold
  have heq : fullRetentionExponents (blockGraph G B) =
      fullRetentionExponents (G.induce (B : Set V)) := by
    ext r
    simp only [fullRetentionExponents, Set.mem_ofPred_eq,
      GraphBlockInduced.kappa_blockGraph_eq_induce]
  rw [heq]

/-- The block maximum on the usual induced block graphs. -/
theorem threshold_eq_max_induced_blocks (hG : G.CliqueFree 3) :
    fullRetentionThreshold G =
      max 2 ((blocks G Finset.univ).sup
        (fun B => fullRetentionThreshold (G.induce (B : Set V)))) := by
  simpa only [threshold_blockGraph_eq_induce] using threshold_eq_max_blocks G hG

end

end UnifiedPSD.GraphThresholdLocality
