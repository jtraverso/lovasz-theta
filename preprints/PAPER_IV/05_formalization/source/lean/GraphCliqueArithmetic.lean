import GeneralMassContact
import GraphCliqueBlocks
import GraphSmallCliques
import GraphBookRetention

/-! Exact arithmetic classification of complete-graph and clique-block retention. -/

namespace UnifiedPSD.GraphCliqueArithmetic
open GraphPoweredRetention GraphEvenClique GraphOddClique GraphSmallCliques
  GraphCliqueBlocks GeneralMassContact FiniteBlockDecomposition

noncomputable section

theorem kappa_even_transcendental (s : ℕ) (hs : 3 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    Transcendental ℚ (kappa (⊤ : SimpleGraph (Fin (2 * s))) r) := by
  rw [kappa_even s (by omega) r hr]
  intro h
  have hden : IsAlgebraic ℚ ((s : ℝ) * (2 * s - 1)) :=
    (isAlgebraic_natCast s).mul
      (((isAlgebraic_natCast 2).mul (isAlgebraic_natCast s)).sub isAlgebraic_one)
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : (s : ℝ) * (2 * s - 1) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
  apply theta_transcendental s hs
  simpa only [div_mul_cancel₀ _ hn] using h.mul hden

theorem kappa_odd_algebraic (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    IsAlgebraic ℚ (kappa (⊤ : SimpleGraph (Fin (2 * s - 1))) r) := by
  rw [kappa_odd s hs r hr]
  rw [div_eq_mul_inv]
  exact isAlgebraic_one.mul
    (((isAlgebraic_natCast 2).mul (isAlgebraic_natCast s)).sub isAlgebraic_one).inv

theorem kappa_four_algebraic (r : ℝ) (hr : 0 ≤ r) :
    IsAlgebraic ℚ (kappa (⊤ : SimpleGraph (Fin 4)) r) := by
  rw [kappa_K4 r hr]
  have hs : IsAlgebraic ℚ (Real.sqrt 3) := IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact isAlgebraic_natCast 3)
  rw [div_eq_mul_inv]
  exact ((isAlgebraic_natCast 3).sub hs).mul (isAlgebraic_natCast 6).inv

/-- Among nontrivial complete graphs, the constant is transcendental exactly
at even orders at least six. -/
theorem kappa_transcendental_iff (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    Transcendental ℚ (kappa (⊤ : SimpleGraph (Fin n)) r) ↔ 6 ≤ n ∧ Even n := by
  have hsmall : ¬ (6 ≤ n ∧ Even n) →
      IsAlgebraic ℚ (kappa (⊤ : SimpleGraph (Fin n)) r) := by
    intro h
    by_cases he : Even n
    · have hn6 : n < 6 := by
        by_contra! hh
        exact h ⟨hh, he⟩
      have hmod := Nat.even_iff.mp he
      have hcases : n = 2 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl
      · rw [GraphBookRetention.kappa_K2 r hr]
        exact isAlgebraic_one
      · exact kappa_four_algebraic r hr
    · have hmod : n % 2 = 1 := by
        have hnot : n % 2 ≠ 0 := fun h0 => he (Nat.even_iff.mpr h0)
        omega
      have heq : n = 2 * (n / 2 + 1) - 1 := by omega
      rw [heq]
      exact kappa_odd_algebraic (n / 2 + 1) (by omega) r hr
  constructor
  · intro h
    by_contra hh
    exact h (hsmall hh)
  · rintro ⟨hn6, he⟩
    have hmod := Nat.even_iff.mp he
    have heq : n = 2 * (n / 2) := by omega
    rw [heq]
    exact kappa_even_transcendental (n / 2) (by omega) r hr

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The arithmetic conclusion of Corollary 5.5 for actual clique blocks. -/
theorem clique_blocks_transcendental_iff (hG : ∃ u v, G.Adj u v)
    (hclique : ∀ B ∈ blocks G Finset.univ, G.IsClique (B : Set V))
    (r : ℝ) (hr : 2 ≤ r) :
    Transcendental ℚ (kappa G r) ↔
      6 ≤ largestBlockOrder G ∧ Even (largestBlockOrder G) := by
  rw [kappa_eq_largest_clique G hG hclique r hr]
  apply kappa_transcendental_iff _ _ r (by linarith)
  obtain ⟨u, v, huv⟩ := hG
  obtain ⟨B, hB, _⟩ := edge_exists_unique_block (Finset.mem_univ u) (Finset.mem_univ v) huv
  have hpair : ({u, v} : Finset V) ⊆ B := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hB.2.1, hB.2.2⟩
  have hc : 2 ≤ B.card := by simpa [huv.ne] using Finset.card_le_card hpair
  exact hc.trans (Finset.le_sup hB.1)

end
end UnifiedPSD.GraphCliqueArithmetic
