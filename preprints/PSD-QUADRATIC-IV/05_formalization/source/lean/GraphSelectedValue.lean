import GraphRationalityAllocation
import GraphRationalityInduced

/-! # Exact support values of selected vertex sets on a fixed ambient graph -/

namespace UnifiedPSD.GraphSelectedValue

open GraphAllocation GraphRationality GraphRationalityAllocation GraphRationalityInduced
open GraphBlockGraphs EdgeLawTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def selectedWeight (w : G.edgeSet → ℝ) (S : Finset V) : (blockGraph G S).edgeSet → ℝ :=
  fun e => w (subgraphEdgeEmbedding (blockGraph_le G S) e)

def selectedValue (w : G.edgeSet → ℝ) (S : Finset V) : ℝ :=
  phi (blockGraph G S) (selectedWeight G w S)

theorem selectedValue_attained (w : G.edgeSet → ℝ) (S : Finset V) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation (blockGraph G S) R ∧
      objective G w R = selectedValue G w S := by
  obtain ⟨R,hR,he⟩ := phi_attained (blockGraph G S) (selectedWeight G w S)
  refine ⟨R,hR,?_⟩
  rw [objective_restrict_of_supported G (blockGraph_le G S) R hR w]
  exact he

theorem objective_le_selectedValue (w : G.edgeSet → ℝ) (S : Finset V)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation (blockGraph G S) R) :
    objective G w R ≤ selectedValue G w S := by
  rw [objective_restrict_of_supported G (blockGraph_le G S) R hR w]
  exact objective_le_phi _ _ R hR

theorem selectedValue_mono (w : G.edgeSet → ℝ) {S T : Finset V} (hST : S ⊆ T) :
    selectedValue G w S ≤ selectedValue G w T := by
  obtain ⟨R,hR,he⟩ := selectedValue_attained G w S
  have hT : SupportedCorrelation (blockGraph G T) R := by
    refine ⟨hR.1,hR.2.1,?_⟩
    intro u v huv hn
    apply hR.2.2 u v huv
    intro ha
    exact hn ⟨ha.1,hST ha.2.1,hST ha.2.2⟩
  rw [← he]
  exact objective_le_selectedValue G w T R hT

/-- If an attaining matrix has zero off-diagonal rows outside T, it
certifies that releasing those vertices preserves the selected optimum. -/
theorem selectedValue_eq_of_zero_rows (w : G.edgeSet → ℝ) {S T : Finset V}
    (hTS : T ⊆ S) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation (blockGraph G S) R)
    (hval : objective G w R = selectedValue G w S)
    (hzero : ∀ u ∉ T, ∀ v, u ≠ v → R u v = 0) :
    selectedValue G w T = selectedValue G w S := by
  apply le_antisymm (selectedValue_mono G w hTS)
  rw [← hval]
  apply objective_le_selectedValue G w T R
  refine ⟨hR.1,hR.2.1,?_⟩
  intro u v huv hn
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · exact hR.2.2 u v huv (fun ha => hn ⟨ha.1,hu,hv⟩)
    · rw [GraphReciprocal.supported_symmetric (blockGraph G S) R hR]
      exact hzero v hv u huv.symm
  · exact hzero u hu v huv

theorem selectedValue_nonneg (w : G.edgeSet → ℝ) (S : Finset V) :
    0 ≤ selectedValue G w S := by
  have hh := objective_le_selectedValue G w S (1 : Matrix V V ℝ)
    (identity_supported (blockGraph G S))
  have hz : objective G w (1 : Matrix V V ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp [GraphPoissonAllocation.edge_ne G e]
  rwa [hz] at hh

end

end UnifiedPSD.GraphSelectedValue
