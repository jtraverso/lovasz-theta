import MaterializedRationalSeparator
import MatchingEllipsoidHeight

/-! # Concrete residual-comparison budget for matching separation

This is the original matching separator with the stored odd-cut implementation
substituted extensionally. The counter measures only its residual comparisons.
The actual ellipsoid center-height theorem discharges the bit-budget premise;
no external capacity or separator-height bound is assumed.
-/

namespace UnifiedPSD.MatchingSeparatorComparisonBound

open OAI.BinaryMatching RationalHeightBounds
open PairMatrixBridge RationalMatchingCoordinates RationalMatchingSeparation
open scoped BigOperators

variable {n : ℕ}

theorem symmetricMatrix_height (x : Pair n → ℚ) (L : ℕ)
    (hx : ∀ e, BitsBound (x e) L) (i j : Fin n) :
    BitsBound (symmetricMatrix x i j) L := by
  unfold symmetricMatrix
  split_ifs <;> first | exact hx _ | exact bits_zero.mono (Nat.zero_le L)

def comparisonBudget (n L : ℕ) : ℕ :=
  (n - 1) * n * n * ((n * n + n * n * L + L + 1) * n ^ 5 + n ^ 3)

def oddSeparator (x : Pair n → ℚ) (threshold : ℚ) : Option (Finset (Fin n)) × ℕ :=
  let cut := MaterializedRationalSeparator.minimumOddCut (symmetricMatrix x) Finset.univ
  (if RationalOddSeparation.cutValue (symmetricMatrix x) cut.1 < threshold
    then some cut.1 else none, cut.2)

@[simp] theorem oddSeparator_fst (x : Pair n → ℚ) (threshold : ℚ) :
    (oddSeparator x threshold).1 = PairMatrixBridge.oddSeparator x threshold := by
  simp only [oddSeparator, MaterializedRationalSeparator.minimumOddCut_fst,
    PairMatrixBridge.oddSeparator, RationalOddSeparation.separate]

theorem oddSeparator_calls (x : Pair n → ℚ) (L : ℕ)
    (hx : ∀ e, BitsBound (x e) L) (heven : Even n) (hn : 2 ≤ n) (threshold : ℚ) :
    (oddSeparator x threshold).2 ≤ comparisonBudget n L := by
  simpa only [oddSeparator, comparisonBudget, Finset.card_univ, Fintype.card_fin] using
    MaterializedRationalSeparator.minimumOddCut_calls (symmetricMatrix x) L
      (symmetricMatrix_height x L hx) Finset.univ (by simpa using heven) (by simpa using hn)

def separate (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) :
    Option (Constraint n) × ℕ :=
  match badBasic ε w K x with
  | some r => (some r, 0)
  | none =>
      let cut := oddSeparator x (1 - ε)
      (cut.1.map Constraint.oddCut, cut.2)

@[simp] theorem separate_fst (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) :
    (separate ε w K x).1 = RationalMatchingSeparation.separate ε w K x := by
  simp only [separate, RationalMatchingSeparation.separate]
  cases badBasic ε w K x <;> simp only [oddSeparator_fst]

theorem separate_calls (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) (L : ℕ)
    (hx : ∀ e, BitsBound (x e) L) (heven : Even n) (hn : 2 ≤ n) :
    (separate ε w K x).2 ≤ comparisonBudget n L := by
  unfold separate
  cases badBasic ε w K x with
  | some _ => exact Nat.zero_le _
  | none => exact oddSeparator_calls x L hx heven hn (1 - ε)

/-- Actual separator input at ellipsoid round `t`. -/
def atState (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) (t : ℕ) :
    Option (Constraint n) × ℕ :=
  separate (WeightedPerfectParameters.epsilon w) w K
    (decode (MatchingEllipsoidHeight.state w K heven hn t).center)

theorem atState_fst (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) (t : ℕ) :
    (atState w K heven hn t).1 =
      RationalMatchingSeparation.separate (WeightedPerfectParameters.epsilon w) w K
        (decode (MatchingEllipsoidHeight.state w K heven hn t).center) :=
  separate_fst _ _ _ _

/-- No supplied bit-height premise remains for these concrete matching states. -/
theorem atState_calls (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n)
    (t : ℕ) (ht : t ≤ MatchingEllipsoidHeight.budget w) :
    (atState w K heven hn t).2 ≤ comparisonBudget n (MatchingEllipsoidHeight.storageExponent w) := by
  apply separate_calls _ _ _ _ _ _ heven (by omega)
  intro e
  exact MatchingEllipsoidHeight.state_center_height w K heven hn t ht ((coordinateEquiv n).symm e)

/-- One separation at each center used by the iterate and its final feasibility check. -/
def totalCalls (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) : ℕ :=
  ∑ t ∈ Finset.range (MatchingEllipsoidHeight.budget w + 1), (atState w K heven hn t).2

theorem totalCalls_le (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 4 ≤ n) :
    totalCalls w K heven hn ≤ (MatchingEllipsoidHeight.budget w + 1) *
      comparisonBudget n (MatchingEllipsoidHeight.storageExponent w) := by
  calc
    _ ≤ ∑ _t ∈ Finset.range (MatchingEllipsoidHeight.budget w + 1),
        comparisonBudget n (MatchingEllipsoidHeight.storageExponent w) := by
      apply Finset.sum_le_sum
      intro t ht
      exact atState_calls w K heven hn t (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using ht)
    _ = _ := by simp

end UnifiedPSD.MatchingSeparatorComparisonBound
