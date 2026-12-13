import OptionalMatchingAlgorithm
import CommonDenominatorBounds

/-! Exact optional matching for arbitrary signed rational weights.

The denominator is computed from the weights on the actual input edges.
Multiplication by this positive integer is exact; no rounding, matching
oracle, or optimizer is supplied. Integer bisection and reconstruction
then produce an optimum matching. The query counts and denominator-size
bounds below remain distinct from total binary running time. -/

open scoped BigOperators
namespace UnifiedPSD.RationalOptionalMatching

open OAI.BinaryMatching SortedMatchingDoubling CommonDenominatorBounds

variable {n : ℕ}

def entries (A : Finset (Pair n)) (w : Pair n → ℚ) : Finset ℚ := A.image w

def denominator (A : Finset (Pair n)) (w : Pair n → ℚ) : ℕ :=
  commonDenominator (entries A w)

def integerWeight (A : Finset (Pair n)) (w : Pair n → ℚ) (e : Pair n) : ℤ :=
  ((denominator A w : ℚ) * w e).num

theorem denominator_pos (A : Finset (Pair n)) (w : Pair n → ℚ) :
    0 < denominator A w := commonDenominator_pos _

theorem integerWeight_eq (A : Finset (Pair n)) (w : Pair n → ℚ)
    {e : Pair n} (he : e ∈ A) :
    (integerWeight A w e : ℚ) = (denominator A w : ℚ) * w e := by
  have hmem : w e ∈ entries A w := Finset.mem_image.mpr ⟨e, he, rfl⟩
  obtain ⟨z, hz⟩ := input_scaledIntegral (entries A w) hmem
  change (denominator A w : ℚ) * w e = (z : ℚ) at hz
  change (((denominator A w : ℚ) * w e).num : ℚ) = _
  rw [hz, Rat.num_intCast]

theorem score_scaled (A M : Finset (Pair n)) (w : Pair n → ℚ) (hMA : M ⊆ A) :
    ((∑ e ∈ M, integerWeight A w e : ℤ) : ℚ) =
      (denominator A w : ℚ) * ∑ e ∈ M, w e := by
  simp only [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact integerWeight_eq A w (hMA he)

/-- Exact rational optimum and the threshold-query counter of the
underlying bisection. -/
def valueWithCount (A : Finset (Pair n)) (w : Pair n → ℚ) : ℚ × ℕ :=
  let r := OptionalMatchingValue.valueWithCount A (integerWeight A w)
  ((r.1 : ℚ) / denominator A w, r.2)

def value (A : Finset (Pair n)) (w : Pair n → ℚ) : ℚ := (valueWithCount A w).1

theorem value_eq (A : Finset (Pair n)) (w : Pair n → ℚ) :
    value A w = (OptionalMatchingValue.value A (integerWeight A w) : ℚ) /
      denominator A w := rfl

theorem value_correct (A : Finset (Pair n)) (w : Pair n → ℚ) :
    (∃ M, M ⊆ A ∧ IsMatching M ∧ (∑ e ∈ M, w e) = value A w) ∧
      ∀ M, M ⊆ A → IsMatching M → (∑ e ∈ M, w e) ≤ value A w := by
  have hD : (0 : ℚ) < denominator A w := by exact_mod_cast denominator_pos A w
  obtain ⟨hatt, hub⟩ := OptionalMatchingValue.value_correct A (integerWeight A w)
  constructor
  · obtain ⟨M, hMA, hM, hs⟩ := hatt
    refine ⟨M, hMA, hM, ?_⟩
    rw [value_eq]
    apply (eq_div_iff hD.ne').mpr
    have hs' : ((∑ e ∈ M, integerWeight A w e : ℤ) : ℚ) =
        (OptionalMatchingValue.value A (integerWeight A w) : ℚ) := by exact_mod_cast hs
    rw [score_scaled A M w hMA] at hs'
    simpa only [mul_comm] using hs'
  · intro M hMA hM
    rw [value_eq]
    apply (le_div_iff₀ hD).mpr
    have hs := hub M hMA hM
    have hs' : ((∑ e ∈ M, integerWeight A w e : ℤ) : ℚ) ≤
        (OptionalMatchingValue.value A (integerWeight A w) : ℚ) := by exact_mod_cast hs
    rw [score_scaled A M w hMA] at hs'
    simpa only [mul_comm] using hs'

theorem value_queries (A : Finset (Pair n)) (w : Pair n → ℚ) :
    (valueWithCount A w).2 ≤
      Nat.clog 2 (OptionalMatchingValue.weightMass A (integerWeight A w) + 1) :=
  OptionalMatchingValue.value_queries A (integerWeight A w)

/-- The actual matching output, with the reconstruction value-query count. -/
def recover (A : Finset (Pair n)) (w : Pair n → ℚ) : Finset (Pair n) × ℕ :=
  OptionalMatchingAlgorithm.recover A (integerWeight A w)

theorem recover_correct (A : Finset (Pair n)) (w : Pair n → ℚ) :
    (recover A w).1 ⊆ A ∧ IsMatching (recover A w).1 ∧
      (∑ e ∈ (recover A w).1, w e) = value A w ∧
      (recover A w).2 ≤ 2 * A.card := by
  obtain ⟨hsub, hmatch, hscore, hqueries⟩ :=
    OptionalMatchingAlgorithm.recover_correct A (integerWeight A w)
  refine ⟨hsub, hmatch, ?_, hqueries⟩
  have hD : (0 : ℚ) < denominator A w := by exact_mod_cast denominator_pos A w
  rw [value_eq]
  apply (eq_div_iff hD.ne').mpr
  have hs' : ((∑ e ∈ (recover A w).1, integerWeight A w e : ℤ) : ℚ) =
      (OptionalMatchingValue.value A (integerWeight A w) : ℚ) := by exact_mod_cast hscore
  rw [score_scaled A (recover A w).1 w hsub] at hs'
  simpa only [mul_comm] using hs'

/-- Complete exact optimality, with no assumptions on weight signs or
graph size and no solver or matching supplied as input. -/
theorem recover_optimal (A : Finset (Pair n)) (w : Pair n → ℚ) :
    (recover A w).1 ⊆ A ∧ IsMatching (recover A w).1 ∧
      (∀ M, M ⊆ A → IsMatching M →
        (∑ e ∈ M, w e) ≤ ∑ e ∈ (recover A w).1, w e) ∧
      (recover A w).2 ≤ 2 * A.card := by
  obtain ⟨hsub, hmatch, hscore, hqueries⟩ := recover_correct A w
  refine ⟨hsub, hmatch, ?_, hqueries⟩
  intro M hMA hM
  rw [hscore]
  exact (value_correct A w).2 M hMA hM

theorem recover_small (hn : n < 2) (A : Finset (Pair n)) (w : Pair n → ℚ) :
    recover A w = (∅, 0) := OptionalMatchingAlgorithm.recover_small hn A _

/-- Reconstruction retains the original scale. Its smaller edge sets
therefore use no more threshold calls than the original integer instance. -/
theorem reconstruction_subproblem_queries (A B : Finset (Pair n)) (w : Pair n → ℚ)
    (hBA : B ⊆ A) :
    (OptionalMatchingValue.valueWithCount B (integerWeight A w)).2 ≤
      Nat.clog 2 (OptionalMatchingValue.weightMass A (integerWeight A w) + 1) :=
  OptionalMatchingAlgorithm.subproblem_queries A B (integerWeight A w) hBA

/-- The computed denominator has a proved input-sensitive binary size.
This is a size bound for one integer, not a machine-time theorem. -/
theorem denominator_binary_length (A : Finset (Pair n)) (w : Pair n → ℚ) (L : ℕ)
    (hw : ∀ e ∈ A, RationalHeightBounds.BitsBound (w e) L) :
    (denominator A w).size ≤ A.card * L + 1 := by
  have hb := CommonDenominatorBounds.commonDenominator_binary_length (entries A w) L (by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    exact hw e he)
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right L (Finset.card_image_le)) 1)

local instance : LinearOrder (Pair n) := OptionalMatchingAlgorithm.edgeOrder n

/-- A proved implementation of the generic value interface for rational
weights. It can replace an assumed value oracle in subsequent graph wrappers. -/
theorem valueOracle (w : Pair n → ℚ) :
    WeightedMatchingRecovery.ValueOracle OptionalMatchingAlgorithm.Compatible w
      (fun A => value A w) := by
  intro A
  obtain ⟨hatt, hub⟩ := value_correct A w
  constructor
  · obtain ⟨M, hMA, hM, hs⟩ := hatt
    exact ⟨M, (OptionalMatchingAlgorithm.feasible_iff A M).mpr ⟨hMA, hM⟩, hs⟩
  · intro M hM
    obtain ⟨hMA, hmatch⟩ := (OptionalMatchingAlgorithm.feasible_iff A M).mp hM
    exact hub M hMA hmatch

end UnifiedPSD.RationalOptionalMatching
