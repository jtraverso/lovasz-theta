import ConcreteGraphExecutionScale
import GraphSelectedBounds

/-! # Numerator and denominator heights of concrete graph messages

The local support bounds sum to the absolute input-weight budget because
canonical block edges partition the original edge set. The same common
denominator scales the modified matching weights formed from messages.
-/

open scoped BigOperators
namespace UnifiedPSD.ConcreteGraphMessageHeight
open CommonDenominatorBounds RationalHeightBounds ConcreteGraphOptimizer
open GraphClassAlgorithm GraphSelectedBounds GraphBlockGraphs GraphBlockEdgePartition
open ComputableBlockEnumeration ConcreteGraphExecutionScale

theorem abs_le_of_bits {q : ℚ} {L : ℕ} (hq : BitsBound q L) :
    |q| ≤ ((2^L : ℕ) : ℚ) := by
  have hn : |(q.num : ℚ)| ≤ ((2^L : ℕ) : ℚ) := by
    have hh : (q.num.natAbs : ℚ) ≤ ((2^L : ℕ) : ℚ) := by exact_mod_cast hq.1
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  calc
    |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      simp only [abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℚ) ≤ q.den)]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)
    _ ≤ _ := hn

theorem bits_of_scaled_abs {D W P Q : ℕ} {q : ℚ} (hD0 : 0 < D)
    (hscale : ScaledIntegral D q) (hq : |q| ≤ (W : ℚ))
    (hD : D ≤ 2^P) (hW : W ≤ 2^Q) : BitsBound q (P+Q) := by
  have hd : q.den ≤ D := Nat.le_of_dvd hD0 (den_dvd_of_scaledIntegral hscale)
  have hn : (q.den : ℚ)*q = (q.num : ℚ) := by
    have hh : (q.num : ℚ) = q*(q.den : ℚ) :=
      (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
    exact (mul_comm _ _).trans hh.symm
  constructor
  · have hh := (scaled_integer_abs_bound hn hq).trans
      (Nat.mul_le_mul (hd.trans hD) hW)
    simpa only [← Nat.pow_add] using hh
  · exact (hd.trans hD).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.le_add_right P Q))

private theorem weight_budget_power (m L : ℕ) : m*2^L ≤ 2^(m+L) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt m.lt_two_pow_self)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem sum_localBudget (w : G.edgeSet → ℚ) :
    (∑ B ∈ computedBlocks G Finset.univ,rationalLocalBudget G w B) = ∑ e,|w e| := by
  rw [computedBlocks_eq,← Finset.sum_coe_sort]
  exact sum_block_edges G (fun e => |w e|)

theorem trace_magnitude (w : G.edgeSet → ℚ) (hG : classTest G = true) :
    ∀ q ∈ trace G w hG,0 ≤ q ∧ q ≤ ∑ e,|w e| := by
  rw [trace_eq]
  have hh := AllocationExecutionBounds.trace_bounds
    (ComputableBlockSchedule.scheduleFromGraph G Finset.univ)
    (localValue G w hG) (rationalLocalBudget G w)
    (fun B _ => rationalLocalBudget_nonneg G w B)
    (fun B hB S hSB => rational_selected_bounds G w hSB (localValue G w hG B S)
      (localValue_correct G w hG B (by rwa [← computedBlocks_eq]) S hSB))
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => by simp)
  simpa only [AllocationExecutionBounds.potential,Finset.sum_const_zero,add_zero,
    sum_localBudget G w] using hh

theorem weight_budget_le (w : G.edgeSet → ℚ) (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    (∑ e,|w e|) ≤ ((Fintype.card G.edgeSet * 2^L : ℕ) : ℚ) := by
  calc
    _ ≤ ∑ _e : G.edgeSet,((2^L : ℕ) : ℚ) :=
      Finset.sum_le_sum (fun e _ => abs_le_of_bits (hw e))
    _ = _ := by simp

def messageBits (m L : ℕ) : ℕ := 64*(L+1)*(m+32*m^2)+m+L

theorem trace_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    ∀ q ∈ trace G w hG,BitsBound q (messageBits (Fintype.card G.edgeSet) L) := by
  intro q hq
  have hden := ConcreteGraphScale.denominator_budget G w hG L hw
  have hdiv := (trace_uniform_denominator G w hG L hw q hq).1
  have hb := trace_magnitude G w hG q hq
  have habs : |q| ≤ ((Fintype.card G.edgeSet * 2^L : ℕ) : ℚ) :=
    (abs_of_nonneg hb.1).le.trans (hb.2.trans (weight_budget_le G w L hw))
  have hh := bits_of_scaled_abs hden.1 (scaledIntegral_of_den_dvd _ _ hdiv)
    habs hden.2.1 (weight_budget_power (Fintype.card G.edgeSet) L)
  simpa only [messageBits,Nat.add_assoc] using hh

def MessageOrZero (w : G.edgeSet → ℚ) (hG : classTest G = true) (q : ℚ) : Prop :=
  q = 0 ∨ q ∈ trace G w hG

theorem messageOrZero_scaled (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) {q : ℚ} (hq : MessageOrZero G w hG q) :
    ScaledIntegral (commonDenominator (ConcreteGraphScale.constants G w hG)) q := by
  rcases hq with rfl | hq
  · exact ScaledIntegral.zero _
  · exact scaledIntegral_of_den_dvd _ _ (trace_uniform_denominator G w hG L hw q hq).1

theorem messageOrZero_bounds (w : G.edgeSet → ℚ) (hG : classTest G = true)
    {q : ℚ} (hq : MessageOrZero G w hG q) : 0 ≤ q ∧ q ≤ ∑ e,|w e| := by
  rcases hq with rfl | hq
  · exact ⟨le_rfl,Finset.sum_nonneg (fun _ _ => abs_nonneg _)⟩
  · exact trace_magnitude G w hG q hq

/-- Modified matching weights formed from any four stored messages or
the zero initialization have polynomial numerator and denominator height. -/
theorem modified_weight_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) (e : G.edgeSet) (a b c d : ℚ)
    (ha : MessageOrZero G w hG a) (hb : MessageOrZero G w hG b)
    (hc : MessageOrZero G w hG c) (hd : MessageOrZero G w hG d) :
    BitsBound (w e+(b-a)+(d-c)) (messageBits (Fintype.card G.edgeSet) L+2) := by
  have hscale : ScaledIntegral (commonDenominator (ConcreteGraphScale.constants G w hG))
      (w e+(b-a)+(d-c)) :=
    ((input_scaledIntegral _ (ConcreteGraphScale.input_mem_constants G w hG e)).add
      ((messageOrZero_scaled G w hG L hw hb).sub (messageOrZero_scaled G w hG L hw ha))).add
      ((messageOrZero_scaled G w hG L hw hd).sub (messageOrZero_scaled G w hG L hw hc))
  have ha' := messageOrZero_bounds G w hG ha
  have hb' := messageOrZero_bounds G w hG hb
  have hc' := messageOrZero_bounds G w hG hc
  have hd' := messageOrZero_bounds G w hG hd
  have he : |w e| ≤ ∑ f,|w f| :=
    Finset.single_le_sum (fun f _ => abs_nonneg (w f)) (Finset.mem_univ e)
  have hm := modified_weight_abs_le (w e) (b-a) (d-c) (∑ f,|w f|) he
    (delta_abs_le a b _ ha'.1 ha'.2 hb'.1 hb'.2)
    (delta_abs_le c d _ hc'.1 hc'.2 hd'.1 hd'.2)
  have hmag : |w e+(b-a)+(d-c)| ≤ ((4*(Fintype.card G.edgeSet * 2^L) : ℕ) : ℚ) := by
    have hW := weight_budget_le G w L hw
    have hW0 : (0 : ℚ) ≤ ((Fintype.card G.edgeSet * 2^L : ℕ) : ℚ) := Nat.cast_nonneg _
    push_cast
    push_cast at hW hW0
    linarith
  have hpower : 4*(Fintype.card G.edgeSet * 2^L) ≤ 2^(Fintype.card G.edgeSet+L+2) := by
    have hh := Nat.mul_le_mul_left 4 (weight_budget_power (Fintype.card G.edgeSet) L)
    simpa only [Nat.pow_add,show (2:ℕ)^2 = 4 from rfl,Nat.mul_comm] using hh
  have hden := ConcreteGraphScale.denominator_budget G w hG L hw
  have hh := bits_of_scaled_abs hden.1 hscale hmag hden.2.1 hpower
  simpa only [messageBits,Nat.add_assoc] using hh

theorem optimize_value_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) :
    BitsBound (optimize G w hG).value (messageBits (Fintype.card G.edgeSet) L) :=
  trace_bits G w hG L hw _ (value_mem_trace G w hG)

end UnifiedPSD.ConcreteGraphMessageHeight
