module
public import Poisson.GeneralMassCriterion
public import Poisson.GeneralMassLaw

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- Existence of a finite matching law with its own marginal benchmark and a common
mean on perfect tests. The witnessing sample space is unrestricted. -/
def GeneralAdmitsMass (r : ℕ) (μ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset (Block r 2)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, pairCompatible blockDisjoint (M i)) ∧
    (∑ i, w i * ((M i).card : ℝ)) = μ ∧
    (∃ c : ℝ, ∀ F, IsUnorderedPartition F → (∑ e ∈ F, inclusionMass w M {e}) = c) ∧
    ∀ a : (Block r 2) → ℝ, (∀ e, 0 ≤ a e) → transform w M Finset.univ a ≤
      Real.exp (∑ e, inclusionMass w M {e} * a e)

/-- A matching on 2r vertices has at most r edges. -/
theorem general_mass_le_rank {r : ℕ} {μ : ℝ} (h : GeneralAdmitsMass r μ) : μ ≤ r := by
  obtain ⟨Ω, _, w, M, hw, hn, hM, hm, _, _⟩ := h
  rw [← hm]
  calc
    _ ≤ ∑ i, w i * (r:ℝ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast block_rank_le (by decide : 0 < 2) _ (hM i)) (hw _)
    _ = r := by rw [← Finset.sum_mul, hn, one_mul]

/-- Feasibility at mass μ in [r−1,r] is equivalent to the single perfect-test ray
inequality. The construction realizes it for every nonnegative edge activity. -/
theorem general_common_mean_mass_iff {r : ℕ} (hr : 2 ≤ r) {μ : ℝ} (h2 : (r:ℝ)-1 ≤ μ) (h3 : μ ≤ r) :
    GeneralAdmitsMass r μ ↔ ∀ t : ℝ, 0 ≤ t → generalLayerRay r μ t ≤ Real.exp (μ*t/(2*(r:ℝ)-1)) := by
  classical
  constructor
  · rintro ⟨Ω, _, w, M, hw, hn, hM, hm, hc, hP⟩
    simpa only [hm] using general_common_mean_ray hr w M hw hn hM hc hP
  · intro h
    obtain ⟨hw,hn,hM,hp,hm⟩ := general_layer_parameters hr h2 h3
    refine ⟨LayerSample r, inferInstance, generalLayerWeight (r:=r) μ, generalLayerEdges,
      hw, hn, hM, hm, ⟨μ/(2*(r:ℝ)-1), ?_⟩, ?_⟩
    · intro F hF
      have hc : F.card = r := unorderedPartition_card (by decide : 0 < 2) hF
      simp only [hp, Finset.sum_const, hc, nsmul_eq_mul]
      have hz : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp [hz]
    · intro a ha
      simpa only [hp, ← Finset.mul_sum] using (general_layer_poisson_iff hr h2 h3).2 h a ha

end PoissonRoute
