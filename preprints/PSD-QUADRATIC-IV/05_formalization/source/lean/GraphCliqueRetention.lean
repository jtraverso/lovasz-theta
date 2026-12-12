import GraphBookRetention
import GraphEmbeddingTransport

/-!
# The exact common-marginal reduction for complete graphs

The all-ones matrix is an actual supported PSD input. Every other input is
coordinatewise dominated by its powered image, so the complete-graph
retention problem is precisely the uniform-marginal matching-law problem.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphCliqueRetention

open GraphAllocation GraphTriangle GraphReciprocal GraphPairCapacity
  GraphPoweredRetention GraphPoissonThinning GraphEmbeddingTransport

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem ones_supported :
    SupportedCorrelation (⊤ : SimpleGraph V) (fun _ _ => (1 : ℝ)) := by
  have h := cliqueMatrix_supported (⊤ : SimpleGraph V) Finset.univ
    (by intro u _ v _ huv; exact huv)
  have he : cliqueMatrix (Finset.univ : Finset V) = (fun _ _ => (1 : ℝ)) := by
    ext u v
    exact cliqueMatrix_entry _ (Finset.mem_univ _) (Finset.mem_univ _)
  rwa [he] at h

omit [Fintype W] [DecidableEq W] in
/-- Every uniformly retained vector is admissible exactly when the constant
marginal vector is admissible. This proves exponent independence. -/
theorem le_kappa_iff_uniform (r t : ℝ) (hr : 0 ≤ r) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ kappa (⊤ : SimpleGraph V) r ↔
      PoissonAdmissible (⊤ : SimpleGraph V) (fun _ => t) := by
  rw [le_kappa_iff _ r t ht₀ ht₁]
  constructor
  · intro h
    have hh := h (fun _ _ => 1) ones_supported
    simpa [poweredEdge] using hh
  · intro h R hR
    apply poissonAdmissible_downward _ h
    · intro e
      exact mul_nonneg ht₀ (Real.rpow_nonneg (abs_nonneg _) _)
    · intro e
      have he : poweredEdge (⊤ : SimpleGraph V) R r e ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (supported_entry_abs_le_one _ R hR _ _) hr
      simpa using mul_le_mul_of_nonneg_left he ht₀

omit [Fintype W] [DecidableEq W] in
theorem uniform_kappa_admissible (r : ℝ) (hr : 0 ≤ r) :
    PoissonAdmissible (⊤ : SimpleGraph V) (fun _ => kappa (⊤ : SimpleGraph V) r) :=
  (le_kappa_iff_uniform r _ hr (kappa_nonneg _ r) (kappa_le_one _ r)).mp le_rfl

omit [Fintype W] [DecidableEq W] in
theorem kappa_exponent_independent (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    kappa (⊤ : SimpleGraph V) r = kappa (⊤ : SimpleGraph V) s := by
  apply le_antisymm
  · exact (le_kappa_iff_uniform s _ hs (kappa_nonneg _ r) (kappa_le_one _ r)).mpr
      (uniform_kappa_admissible r hr)
  · exact (le_kappa_iff_uniform r _ hr (kappa_nonneg _ s) (kappa_le_one _ s)).mpr
      (uniform_kappa_admissible s hs)

def completeEmbedding (f : V ↪ W) :
    (⊤ : SimpleGraph V) ↪g (⊤ : SimpleGraph W) where
  toFun := f
  inj' := f.injective
  map_rel_iff' := by intro u v; simp

/-- Complete-graph constants decrease with order, including arbitrary
vertex presentations and independent nonnegative exponents. -/
theorem kappa_antitone_embedding (f : V ↪ W) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    kappa (⊤ : SimpleGraph W) s ≤ kappa (⊤ : SimpleGraph V) r := by
  apply (le_kappa_iff_uniform r _ hr (kappa_nonneg _ s) (kappa_le_one _ s)).mpr
  obtain ⟨law⟩ := uniform_kappa_admissible (V := W) s hs
  exact ⟨restrictEmbeddingLaw (completeEmbedding f) (fun _ => kappa (⊤ : SimpleGraph W) s) law⟩

theorem kappa_eq_of_equiv (f : V ≃ W) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph V) r = kappa (⊤ : SimpleGraph W) r :=
  le_antisymm (kappa_antitone_embedding f.symm.toEmbedding r r hr hr)
    (kappa_antitone_embedding f.toEmbedding r r hr hr)

end

end UnifiedPSD.GraphCliqueRetention
