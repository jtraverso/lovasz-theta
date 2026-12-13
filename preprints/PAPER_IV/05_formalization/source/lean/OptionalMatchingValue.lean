import WeightedPerfectDecision
import SortedMatchingDoubling
import NatThresholdBisection

/-! Exact optional matching values for arbitrary signed integer weights.

The decision program reduces to perfect matching on two copies of the
vertices. Bisection then returns the optimum in the interval from zero to
the sum of absolute weights. There is no supplied matching or decision
oracle. The counter bounds threshold calls, not total binary running time. -/

open scoped BigOperators
namespace UnifiedPSD.OptionalMatchingValue

open OAI.BinaryMatching SortedMatchingDoubling

variable {n : ℕ}

/-- The empty matching is allowed, including on graphs with fewer than
two vertices. -/
theorem empty_matching : IsMatching (∅ : Finset (Pair n)) := by
  intro v e he
  simp at he

theorem edgeSet_eq_empty_of_small (hn : n < 2) (A : Finset (Pair n)) : A = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e _
  have he := e.property
  have hj := e.val.2.isLt
  change e.val.1.val < e.val.2.val at he
  omega

theorem doubled_even (n : ℕ) : Even (n + n) := ⟨n, rfl⟩

/-- A concrete Boolean procedure for the optional matching threshold. -/
def decideThreshold (A : Finset (Pair n)) (w : Pair n → ℤ) (K : ℤ) : Bool :=
  if hn : 2 ≤ n then
    WeightedPerfectDecision.decideThreshold (liftedWeight A w) K
      (doubled_even n) (by omega)
  else decide (K ≤ 0)

theorem decideThreshold_correct (A : Finset (Pair n)) (w : Pair n → ℤ) (K : ℤ) :
    decideThreshold A w K = true ↔
      ∃ M, M ⊆ A ∧ IsMatching M ∧ K ≤ ∑ e ∈ M, w e := by
  by_cases hn : 2 ≤ n
  · simp only [decideThreshold, hn, dite_true]
    rw [WeightedPerfectDecision.decideThreshold_correct]
    exact (threshold_iff A w K).symm
  · have hA := edgeSet_eq_empty_of_small (by omega : n < 2) A
    simp only [decideThreshold, hn, dite_false, decide_eq_true_eq]
    constructor
    · intro hK
      refine ⟨∅, Finset.empty_subset _, empty_matching, ?_⟩
      simpa using hK
    · rintro ⟨M, hM, _, hK⟩
      have hM0 : M = ∅ := Finset.subset_empty.mp (hA ▸ hM)
      simpa [hM0] using hK

/-- A natural upper bound, valid even when some or all weights are negative. -/
def weightMass (A : Finset (Pair n)) (w : Pair n → ℤ) : ℕ :=
  ∑ e ∈ A, (w e).natAbs

theorem score_le_weightMass (A M : Finset (Pair n)) (w : Pair n → ℤ) (hMA : M ⊆ A) :
    (∑ e ∈ M, w e) ≤ (weightMass A w : ℤ) := by
  calc
    (∑ e ∈ M, w e) ≤ ∑ e ∈ M, ((w e).natAbs : ℤ) :=
      Finset.sum_le_sum fun _ _ => Int.le_natAbs
    _ ≤ ∑ e ∈ A, ((w e).natAbs : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hMA (by intros; positivity)
    _ = (weightMass A w : ℤ) := by simp [weightMass]

theorem weightMass_mono {A B : Finset (Pair n)} (w : Pair n → ℤ) (hAB : A ⊆ B) :
    weightMass A w ≤ weightMass B w := by
  exact Finset.sum_le_sum_of_subset hAB

theorem threshold_zero (A : Finset (Pair n)) (w : Pair n → ℤ) :
    decideThreshold A w 0 = true := by
  apply (decideThreshold_correct A w 0).mpr
  exact ⟨∅, Finset.empty_subset _, empty_matching, by simp⟩

theorem threshold_upper (A : Finset (Pair n)) (w : Pair n → ℤ) :
    decideThreshold A w (weightMass A w + 1) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨M, hMA, _, hK⟩ := (decideThreshold_correct A w _).mp h
  have hb := score_le_weightMass A M w hMA
  omega

theorem threshold_downward (A : Finset (Pair n)) (w : Pair n → ℤ)
    (a b : ℤ) (hab : a ≤ b) (hb : decideThreshold A w b = true) :
    decideThreshold A w a = true := by
  obtain ⟨M, hMA, hM, hK⟩ := (decideThreshold_correct A w b).mp hb
  exact (decideThreshold_correct A w a).mpr ⟨M, hMA, hM, hab.trans hK⟩

/-- The first component is the optimum; the second counts the actual
threshold calls made by the bisection program. -/
def valueWithCount (A : Finset (Pair n)) (w : Pair n → ℤ) : ℕ × ℕ :=
  NatThresholdBisection.search (fun k => decideThreshold A w k) 0 (weightMass A w + 1)

def value (A : Finset (Pair n)) (w : Pair n → ℤ) : ℕ := (valueWithCount A w).1

theorem value_boundary (A : Finset (Pair n)) (w : Pair n → ℤ) :
    decideThreshold A w (value A w) = true ∧
      decideThreshold A w (value A w + 1) = false := by
  have hb := NatThresholdBisection.search_boundary (fun k => decideThreshold A w k)
    0 (weightMass A w + 1) (by omega) (threshold_zero A w) (by
      simpa using threshold_upper A w)
  simpa only [value, valueWithCount, Nat.cast_add, Nat.cast_one] using hb.2.2

/-- The computed value is attained by a matching and bounds every matching. -/
theorem value_correct (A : Finset (Pair n)) (w : Pair n → ℤ) :
    (∃ M, M ⊆ A ∧ IsMatching M ∧ (∑ e ∈ M, w e) = (value A w : ℤ)) ∧
      ∀ M, M ⊆ A → IsMatching M → (∑ e ∈ M, w e) ≤ (value A w : ℤ) := by
  obtain ⟨hyes, hno⟩ := value_boundary A w
  have hub : ∀ M, M ⊆ A → IsMatching M →
      (∑ e ∈ M, w e) ≤ (value A w : ℤ) := by
    intro M hMA hM
    by_contra hlt
    have hK : (value A w : ℤ) + 1 ≤ ∑ e ∈ M, w e := by omega
    have hy := (decideThreshold_correct A w _).mpr ⟨M, hMA, hM, hK⟩
    rw [hno] at hy
    contradiction
  obtain ⟨M, hMA, hM, hK⟩ := (decideThreshold_correct A w _).mp hyes
  exact ⟨⟨M, hMA, hM, le_antisymm (hub M hMA hM) hK⟩, hub⟩

/-- At most ceiling(log₂(1 + sum |w|)) perfect-matching threshold calls.
This statement is about oracle-free program calls, not their bit cost. -/
theorem value_queries (A : Finset (Pair n)) (w : Pair n → ℤ) :
    (valueWithCount A w).2 ≤ Nat.clog 2 (weightMass A w + 1) := by
  simpa only [valueWithCount, Nat.sub_zero] using
    NatThresholdBisection.search_queries (fun k => decideThreshold A w k)
      0 (weightMass A w + 1)

theorem value_le_weightMass (A : Finset (Pair n)) (w : Pair n → ℤ) :
    value A w ≤ weightMass A w := by
  obtain ⟨M, hMA, _, hM⟩ := (value_correct A w).1
  have hb := score_le_weightMass A M w hMA
  rw [hM] at hb
  exact_mod_cast hb

theorem value_empty (w : Pair n → ℤ) : value ∅ w = 0 := by
  have hb := value_le_weightMass ∅ w
  simpa [weightMass] using hb

theorem value_small (hn : n < 2) (A : Finset (Pair n)) (w : Pair n → ℤ) :
    value A w = 0 := by
  rw [edgeSet_eq_empty_of_small hn A, value_empty]

end UnifiedPSD.OptionalMatchingValue
