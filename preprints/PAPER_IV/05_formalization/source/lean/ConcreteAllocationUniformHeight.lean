import ConcreteGraphStateHeight

/-! # Schedule-independent binary heights for every correct local selector

The binary preprocessing may choose a different leaf order or break local
ties differently. The same finite constant table still scales its complete
trace, because every local rational value equals the selected support value.
-/

open scoped BigOperators
namespace UnifiedPSD.ConcreteAllocationUniformHeight
open ConstructiveAllocationDP ConstructiveAllocationTrace BlockAllocationDP
open ConcreteGraphMessageHeight ConcreteGraphStateHeight CommonDenominatorBounds
open RationalHeightBounds GraphClassAlgorithm FiniteBlockDecomposition GraphSelectedValue
open GraphSelectedBounds ComputableBlockEnumeration GraphBlockEdgePartition

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (w : G.edgeSet → ℚ) (hG : classTest G = true)
  (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
  (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
    (localValue B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S)

include hlocal in
theorem local_scaled (B : Finset (Fin n)) (hB : B ∈ blocks G Finset.univ)
    (S : Finset (Fin n)) (hSB : S ⊆ B) :
    ScaledIntegral (commonDenominator (ConcreteGraphScale.constants G w hG)) (localValue B S) := by
  have he : localValue B S = ConcreteGraphOptimizer.localValue G w hG B S := by
    exact_mod_cast (hlocal B hB S hSB).trans
      (ConcreteGraphOptimizer.localValue_correct G w hG B hB S hSB).symm
  rw [he]
  exact ConcreteGraphScale.localValue_scaled G w hG B (by rwa [computedBlocks_eq]) S hSB

variable (schedule : Schedule (blocks G Finset.univ)) (select : Selector (Fin n))
  (hselect : SelectorCorrect (blocks G Finset.univ) localValue select)

include hlocal hselect in
theorem trace_scaled :
    ∀ q ∈ ConstructiveAllocationTrace.trace schedule localValue select (fun _ => 0) (fun _ => 0),
      ScaledIntegral (commonDenominator (ConcreteGraphScale.constants G w hG)) q := by
  rw [ConstructiveAllocationTrace.trace_eq schedule localValue select hselect _ _ (fun _ => le_rfl)]
  exact AllocationExecutionArithmetic.trace_scaled _ schedule localValue
    (local_scaled G w hG localValue hlocal) _ _
    (fun _ => ScaledIntegral.zero _) (fun _ => ScaledIntegral.zero _)

include hlocal hselect in
theorem trace_magnitude :
    ∀ q ∈ ConstructiveAllocationTrace.trace schedule localValue select (fun _ => 0) (fun _ => 0),
      0 ≤ q ∧ q ≤ ∑ e,|w e| := by
  rw [ConstructiveAllocationTrace.trace_eq schedule localValue select hselect _ _ (fun _ => le_rfl)]
  have hh := AllocationExecutionBounds.trace_bounds schedule localValue (rationalLocalBudget G w)
    (fun B _ => rationalLocalBudget_nonneg G w B)
    (fun B hB S hSB => rational_selected_bounds G w hSB (localValue B S) (hlocal B hB S hSB))
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => by simp)
  have hsum : (∑ B ∈ blocks G Finset.univ,rationalLocalBudget G w B) = ∑ e,|w e| := by
    simpa only [computedBlocks_eq] using ConcreteGraphMessageHeight.sum_localBudget G w
  simpa only [AllocationExecutionBounds.potential,Finset.sum_const_zero,add_zero,hsum] using hh

include hG hlocal hselect in
theorem trace_bits (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    ∀ q ∈ ConstructiveAllocationTrace.trace schedule localValue select (fun _ => 0) (fun _ => 0),
      BitsBound q (messageBits (Fintype.card G.edgeSet) L) := by
  intro q hq
  have hd := ConcreteGraphScale.denominator_budget G w hG L hw
  have hs := trace_scaled G w hG localValue hlocal schedule select hselect q hq
  have hb := trace_magnitude G w localValue hlocal schedule select hselect q hq
  have habs : |q| ≤ ((Fintype.card G.edgeSet*2^L : ℕ) : ℚ) :=
    (abs_of_nonneg hb.1).le.trans (hb.2.trans (weight_budget_le G w L hw))
  have hpower : Fintype.card G.edgeSet*2^L ≤ 2^(Fintype.card G.edgeSet+L) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := Fintype.card G.edgeSet)))
  simpa only [messageBits,Nat.add_assoc] using bits_of_scaled_abs hd.1 hs habs hd.2.1 hpower

include hG hlocal hselect in
/-- Every pair of rational arrays visited by any valid implementation of
the allocation recurrence has the same explicit polynomial entry height. -/
theorem everyState_bits (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    EveryState (fun F0 F1 => ∀ v,
      BitsBound (F0 v) (messageBits (Fintype.card G.edgeSet) L) ∧
      BitsBound (F1 v) (messageBits (Fintype.card G.edgeSet) L))
      schedule localValue select (fun _ => 0) (fun _ => 0) := by
  apply everyState_in schedule localValue select _ _
    {q | BitsBound q (messageBits (Fintype.card G.edgeSet) L)}
  · exact bits_zero.mono (Nat.zero_le _)
  · intro v
    exact ⟨bits_zero.mono (Nat.zero_le _),bits_zero.mono (Nat.zero_le _)⟩
  · exact trace_bits G w hG localValue hlocal schedule select hselect L hw

theorem graph_edges_le_square : Fintype.card G.edgeSet ≤ n^2 :=
  (Fintype.card_le_of_injective (SortedGraphMatching.encode G)
    (SortedGraphMatching.encode_injective G)).trans OAI.BinaryMatching.q_le_square

theorem messageBits_polynomial (N : ℕ) (hn : n ≤ N) :
    messageBits (Fintype.card G.edgeSet) N ≤ 3000*(N+1)^5 := by
  let P := N+1
  let m := Fintype.card G.edgeSet
  have hp : 1 ≤ P := by omega
  have hm : m ≤ P^2 := (graph_edges_le_square G).trans (by gcongr; omega)
  have hm2 : m^2 ≤ P^4 := by simpa only [← pow_mul] using Nat.pow_le_pow_left hm 2
  have hp24 : P^2 ≤ P^4 := Nat.pow_le_pow_right hp (by omega)
  have hp15 : P ≤ P^5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by omega)
  have hp25 : P^2 ≤ P^5 := Nat.pow_le_pow_right hp (by omega)
  have hbracket : m+32*m^2 ≤ 33*P^4 := by omega
  have hh : 64*(N+1)*(m+32*m^2) ≤ 64*P*(33*P^4) := by gcongr
  have hh' : 64*(N+1)*(m+32*m^2) ≤ 2112*P^5 := by
    calc
      _ ≤ 64*P*(33*P^4) := hh
      _ = _ := by ring
  have hNP : N ≤ P := by omega
  change 64*(N+1)*(m+32*m^2)+m+N ≤ 3000*P^5
  have hm_bound := hm.trans hp25
  have hN_bound := hNP.trans hp15
  omega

end UnifiedPSD.ConcreteAllocationUniformHeight
