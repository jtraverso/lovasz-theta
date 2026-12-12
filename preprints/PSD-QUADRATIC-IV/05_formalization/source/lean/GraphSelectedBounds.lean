import GraphSelectedValue

/-! # Actual support values satisfy the magnitude budget used by the DP -/

open scoped BigOperators

namespace UnifiedPSD.GraphSelectedBounds

open GraphSelectedValue GraphRationality GraphAllocation GraphBlockGraphs
open GraphReciprocal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem objective_le_abs_sum (w : G.edgeSet → ℝ) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) : objective G w R ≤ ∑ e,|w e| := by
  apply Finset.sum_le_sum
  intro e _
  have hx := supported_entry_abs_le_one G R hR (edgeLeft G e) (edgeRight G e)
  have hsq : (R (edgeLeft G e) (edgeRight G e)) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (R (edgeLeft G e) (edgeRight G e)),abs_nonneg (R (edgeLeft G e) (edgeRight G e))]
  calc
    w e * (R (edgeLeft G e) (edgeRight G e)) ^ 2 ≤
        |w e| * (R (edgeLeft G e) (edgeRight G e)) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |w e| * 1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = |w e| := mul_one _

def localBudget (w : G.edgeSet → ℝ) (B : Finset V) : ℝ :=
  ∑ e : (blockGraph G B).edgeSet,|selectedWeight G w B e|

theorem selectedValue_le_localBudget (w : G.edgeSet → ℝ) {S B : Finset V}
    (hSB : S ⊆ B) : selectedValue G w S ≤ localBudget G w B := by
  apply (selectedValue_mono G w hSB).trans
  obtain ⟨R,hR,hvalue⟩ := phi_attained (blockGraph G B) (selectedWeight G w B)
  change phi (blockGraph G B) (selectedWeight G w B) ≤ _
  rw [← hvalue]
  exact objective_le_abs_sum _ _ R hR

theorem selectedValue_bounds (w : G.edgeSet → ℝ) {S B : Finset V}
    (hSB : S ⊆ B) :
    0 ≤ selectedValue G w S ∧ selectedValue G w S ≤ localBudget G w B :=
  ⟨selectedValue_nonneg G w S,selectedValue_le_localBudget G w hSB⟩

def rationalLocalBudget (w : G.edgeSet → ℚ) (B : Finset V) : ℚ :=
  ∑ e : (blockGraph G B).edgeSet,
    |w (EdgeLawTransport.subgraphEdgeEmbedding (blockGraph_le G B) e)|

theorem cast_rationalLocalBudget (w : G.edgeSet → ℚ) (B : Finset V) :
    (rationalLocalBudget G w B : ℝ) = localBudget G (fun e => (w e : ℝ)) B := by
  simp [rationalLocalBudget,localBudget,selectedWeight]

theorem rationalLocalBudget_nonneg (w : G.edgeSet → ℚ) (B : Finset V) :
    0 ≤ rationalLocalBudget G w B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- The local numeric table receives its bound from an actual PSD
maximizer, rather than a supplied message-size premise. -/
theorem rational_selected_bounds (w : G.edgeSet → ℚ) {S B : Finset V}
    (hSB : S ⊆ B) (q : ℚ)
    (hq : (q : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    0 ≤ q ∧ q ≤ rationalLocalBudget G w B := by
  obtain ⟨h0,h1⟩ := selectedValue_bounds G (fun e => (w e : ℝ)) hSB
  rw [← hq] at h0 h1
  rw [← cast_rationalLocalBudget] at h1
  exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩

end

end UnifiedPSD.GraphSelectedBounds
