import BlockAllocationDP
import GraphAllocationStateIdentity
import GraphRationalOptimizer

/-!
# Exact evaluation of graph support values by the block dynamic program

The finite-message semantics is connected to the actual PSD domain in both
directions. The local numerical table is certified by selected support
values; efficient local evaluation is supplied separately by book pruning
and triangle-free matching reduction.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphAllocationDP

open GraphAllocation GraphRationality GraphRationalityRestriction GraphRationalOptimizer
open GraphSelectedValue GraphAllocationStateIdentity BlockAllocationStates
open BlockAllocationDP FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A certified local table makes the linear-length block schedule an
exact evaluation of the original signed PSD objective. -/
theorem phi_eq_run (w : G.edgeSet → ℝ)
    (schedule : Schedule (blocks G Finset.univ))
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ, ∀ S ⊆ B,
      (localValue B S : ℝ) = selectedValue G w S) :
    phi G w = (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) := by
  obtain ⟨⟨s,hs,he⟩,hmax⟩ := run_zero_correct schedule localValue
  have hsum (s : Selection V) (hs : Feasible (blocks G Finset.univ) s) :
      ((∑ B ∈ blocks G Finset.univ,localValue B (s B) : ℚ) : ℝ) =
        ∑ B ∈ blocks G Finset.univ,selectedValue G w (s B) := by
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro B hB
    exact hlocal B hB (s B) (hs.1 B hB)
  obtain ⟨R,hR,hval⟩ := selected_state_realization G w s hs
  have hscore : objective G w R = (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) := by
    rw [hval,← hsum s hs,he]
  rw [← hscore]
  apply phi_eq_of_maximizer G w R hR
  intro M hM
  obtain ⟨t,ht,hbound⟩ := exists_dominating_selected_state G w M hM
  apply hbound.trans
  rw [hscore,← hsum t ht]
  exact_mod_cast hmax t ht

/-- A rational selected table exists whenever universal rationality has
already been proved. This is only a correctness table, not a complexity
claim or an assumed local optimizer. -/
theorem exists_rational_local_table (hG : UniversallyRational G) (w : G.edgeSet → ℚ) :
    ∃ localValue : Finset V → Finset V → ℚ,
      ∀ B ∈ blocks G Finset.univ, ∀ S ⊆ B,
        (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  have hex (S : Finset V) := universallyRational_blockGraph G hG S
    (fun e => w (EdgeLawTransport.subgraphEdgeEmbedding (GraphBlockGraphs.blockGraph_le G S) e))
  choose q hq using hex
  refine ⟨fun _ S => q S,?_⟩
  intro B _ S _
  exact (hq S).symm

/-- The exact value and an actual rational squared-coordinate optimizer
are obtained with a schedule derived from G, without supplied PSD pieces. -/
theorem exact_rational_dp (hG : RationalOptimizers G) (w : G.edgeSet → ℚ) :
    ∃ schedule : Schedule (blocks G Finset.univ),
      schedule.length = (blocks G Finset.univ).card ∧
      ∃ localValue : Finset V → Finset V → ℚ,
        (∀ B ∈ blocks G Finset.univ, ∀ S ⊆ B,
          (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) ∧
        phi G (fun e => (w e : ℝ)) = (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) ∧
        ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧ RationalSquares R ∧
          objective G (fun e => (w e : ℝ)) R =
            (run schedule localValue (fun _ => 0) (fun _ => 0) : ℝ) := by
  obtain ⟨schedule⟩ := exists_schedule (blocks G Finset.univ) (Finset.Subset.refl _)
  obtain ⟨localValue,hlocal⟩ := exists_rational_local_table G hG.universallyRational w
  have hp := phi_eq_run G (fun e => (w e : ℝ)) schedule localValue hlocal
  obtain ⟨R,hR,hq,hval⟩ := hG w
  exact ⟨schedule,schedule.length_eq_card,localValue,hlocal,hp,R,hR,hq,hval.trans hp⟩

end

end UnifiedPSD.GraphAllocationDP
