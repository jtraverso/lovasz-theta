import PoissonGraphBridge

/-! Even complete-graph retention from the checked general Poisson optimum. -/

open scoped BigOperators

namespace UnifiedPSD.GraphEvenClique

open GraphPairCapacity GraphPoweredRetention GraphCliqueRetention
  PoissonGraphBridge PoissonRankTwo PoissonMatching PoissonRoute

noncomputable section

/-- The optimal common-perfect-test matching mass of the published Poisson theorem. -/
def theta (s : ℕ) (hs : 2 ≤ s) : ℝ := Classical.choose (general_common_mean_optimum hs)

theorem theta_spec (s : ℕ) (hs : 2 ≤ s) :
    theta s hs ∈ Set.Ioo ((s : ℝ) - 1) (s : ℝ) ∧
      IsGreatest {m : ℝ | GeneralAdmitsMass s m} (theta s hs) :=
  Classical.choose_spec (general_common_mean_optimum hs)

theorem card_pair_blocks (s : ℕ) : Fintype.card (Block s 2) = s * (2 * s - 1) := by
  simp [Block, Fintype.card_prod, Nat.choose_two_right]
  rw [show s * 2 * (s * 2 - 1) = (s * (2 * s - 1)) * 2 by rw [mul_comm 2 s]; ac_rfl]
  omega

theorem card_pair_blocks_real (s : ℕ) (hs : 1 ≤ s) :
    (Fintype.card (Block s 2) : ℝ) = (s : ℝ) * (2 * s - 1) := by
  rw [card_pair_blocks, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * s)]
  push_cast
  rfl

theorem uniform_admits_mass (s : ℕ) (hs : 2 ≤ s) (t : ℝ)
    (ht : PoissonAdmissible (⊤ : SimpleGraph (Fin s × Fin 2)) (fun _ => t)) :
    GeneralAdmitsMass s ((s : ℝ) * (2 * s - 1) * t) := by
  obtain ⟨law⟩ := ht
  let M := fun ω : MatchingState (⊤ : SimpleGraph (Fin s × Fin 2)) =>
    ω.val.map edgeBlockEquiv.toEmbedding
  let lawB : FinitePoissonLaw M (fun _ : Block s 2 => t) := pairBlockLaw (fun _ => t) law
  have hinc (e : Block s 2) : inclusionMass lawB.weight M {e} = t :=
    law_inclusion_single M (fun _ => t) lawB e
  refine ⟨MatchingState (⊤ : SimpleGraph (Fin s × Fin 2)), inferInstance, lawB.weight,
    M, lawB.nonneg, lawB.normalized, ?_, ?_, ⟨(s : ℝ) * t, ?_⟩, ?_⟩
  · intro ω
    exact mapped_matching ω
  · rw [law_total_mass M (fun _ => t) lawB]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pair_blocks_real s (by omega)]
  · intro F hF
    simp only [hinc, Finset.sum_const, unorderedPartition_card (by decide : 0 < 2) hF,
      nsmul_eq_mul]
  · intro a ha
    rw [transform_univ]
    simp only [hinc]
    exact lawB.poisson a ha

theorem uniform_theta_admissible (s : ℕ) (hs : 2 ≤ s) :
    PoissonAdmissible (⊤ : SimpleGraph (Fin s × Fin 2))
      (fun _ => theta s hs / ((s : ℝ) * (2 * s - 1))) := by
  have hθ := theta_spec s hs
  have hray := (general_common_mean_mass_iff hs hθ.1.1.le hθ.1.2.le).mp hθ.2.1
  obtain ⟨hw, hn, hM, hm, _⟩ := general_layer_parameters hs hθ.1.1.le hθ.1.2.le
  let z : Block s 2 → ℝ := fun _ => theta s hs / ((s : ℝ) * (2 * s - 1))
  have hp : ∀ a : Block s 2 → ℝ, (∀ e, 0 ≤ a e) →
      transform (generalLayerWeight (theta s hs)) generalLayerEdges Finset.univ a ≤
        Real.exp (∑ e, z e * a e) := by
    intro a ha
    simpa only [z, ← Finset.mul_sum] using
      (general_layer_poisson_iff hs hθ.1.1.le hθ.1.2.le).mpr hray a ha
  exact graphLaw_of_pairBlocks generalLayerEdges z hM
    (finiteLawOfSource _ _ z hw hn hm hp)

/-- The even-order formula in (5.7), with no common-mean premise on the input matrix. -/
theorem kappa_even_product (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin s × Fin 2)) r =
      theta s hs / ((s : ℝ) * (2 * s - 1)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hC : 0 < (s : ℝ) * (2 * s - 1) := mul_pos (by linarith) (by linarith)
  have hθ := theta_spec s hs
  have ht₀ : 0 ≤ theta s hs / ((s : ℝ) * (2 * s - 1)) := div_nonneg (by linarith [hθ.1.1]) hC.le
  have ht₁ : theta s hs / ((s : ℝ) * (2 * s - 1)) ≤ 1 := by
    apply (div_le_one hC).mpr
    nlinarith [hθ.1.2]
  apply le_antisymm
  · apply (le_div_iff₀ hC).mpr
    have hm := uniform_admits_mass s hs _ (uniform_kappa_admissible r hr)
    have hle := hθ.2.2 hm
    nlinarith
  · exact (le_kappa_iff_uniform r _ hr ht₀ ht₁).mpr (uniform_theta_admissible s hs)

/-- The same formula for the standard vertex set `Fin (2*s)`. -/
theorem kappa_even (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin (2 * s))) r =
      theta s hs / ((s : ℝ) * (2 * s - 1)) := by
  let e : (Fin s × Fin 2) ≃ Fin (2 * s) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))
  rw [← kappa_eq_of_equiv e r hr]
  exact kappa_even_product s hs r hr

end

end UnifiedPSD.GraphEvenClique
