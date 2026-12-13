import GraphCliqueRetention
import GraphLocalityTheorems
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Largest-block formula for graphs whose nontrivial blocks are cliques. -/

namespace UnifiedPSD.GraphCliqueBlocks

open GraphPoweredRetention GraphCliqueRetention GraphLocalityTheorems
  FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def largestBlockOrder : ℕ := (blocks G Finset.univ).sup Finset.card

omit [Fintype V] in
theorem kappa_induced_clique (B : Finset V) (hB : G.IsClique (B : Set V))
    (r : ℝ) (hr : 0 ≤ r) :
    kappa (G.induce (B : Set V)) r = kappa (⊤ : SimpleGraph (Fin B.card)) r := by
  let e : B ≃ Fin B.card := Fintype.equivOfCardEq (by simp)
  simpa only [G.induce_eq_top.mpr hB] using kappa_eq_of_equiv e r hr

/-- The structural identity (5.9), with the actual graph-theoretic blocks. -/
theorem kappa_eq_largest_clique (hG : ∃ u v, G.Adj u v)
    (hclique : ∀ B ∈ blocks G Finset.univ, G.IsClique (B : Set V))
    (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = kappa (⊤ : SimpleGraph (Fin (largestBlockOrder G))) r := by
  have hn : (blocks G Finset.univ).Nonempty := by
    obtain ⟨u, v, huv⟩ := hG
    obtain ⟨B, hB, _⟩ := edge_exists_unique_block (Finset.mem_univ u) (Finset.mem_univ v) huv
    exact ⟨B, hB.1⟩
  obtain ⟨Bmax, hBmax, hcard⟩ := Finset.exists_mem_eq_sup (blocks G Finset.univ) hn Finset.card
  have hr₀ : 0 ≤ r := by linarith
  rw [kappa_eq_min_induced_blocks G r hr hn]
  apply le_antisymm
  · have hle := Finset.inf'_le (fun B : Finset V => kappa (G.induce (B : Set V)) r) hBmax
    rw [kappa_induced_clique G Bmax (hclique Bmax hBmax) r hr₀] at hle
    exact hle.trans_eq (congrArg (fun n : ℕ => kappa (⊤ : SimpleGraph (Fin n)) r) hcard.symm)
  · apply Finset.le_inf'
    intro B hB
    rw [kappa_induced_clique G B (hclique B hB) r hr₀]
    have hle : B.card ≤ largestBlockOrder G := Finset.le_sup hB
    exact kappa_antitone_embedding (Fin.castLEEmb hle) r r hr₀ hr₀

end

end UnifiedPSD.GraphCliqueBlocks
