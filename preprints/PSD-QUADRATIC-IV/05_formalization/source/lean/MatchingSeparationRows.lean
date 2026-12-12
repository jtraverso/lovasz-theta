import RationalMatchingCoordinates
import OAI.Combinatorics.KMedianRecovery.Recovery.Row

/-! Literal affine rows for the executable perfect-matching separator.
All coordinates are computed from the graph order. The valid-row family
is specified by its graph inequalities, but it is not enumerated. -/

open scoped BigOperators

namespace UnifiedPSD.MatchingSeparationRows

open OAI.BinaryMatching OAI.MetricKMedianRecovery.RationalLinearFeasibility
open RationalMatchingSeparation RationalMatchingCoordinates

variable {n : ℕ}

def row (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) : Row (dimension n) where
  coeff i := coefficients w r (coordinateEquiv n i)
  bound := bound ε K r

theorem row_value (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n)
    (v : Fin (dimension n) → ℚ) :
    (row ε w K r).value v = ∑ e, coefficients w r e * decode v e :=
  sum_decode _ _

theorem row_holds (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n)
    (v : Fin (dimension n) → ℚ) :
    (row ε w K r).Holds v ↔ Holds ε w K (decode v) r := by
  change (row ε w K r).value v ≤ bound ε K r ↔ _
  rw [row_value]
  exact (holds_iff_row ε w K (decode v) r).symm

def valid (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) : Set (Row (dimension n)) :=
  {r | ∃ c : Constraint n, Admissible c ∧ row ε w K c = r}

theorem feasible_iff_labels (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) :
    Feasible ε w K x ↔ ∀ r : Constraint n, Admissible r → Holds ε w K x r := by
  constructor
  · intro h r hr
    cases r with
    | lower e => exact (h.1.1 e).1
    | upper e => exact (h.1.1 e).2
    | degreeLower v => exact (h.1.2.1 v).1
    | degreeUpper v => exact (h.1.2.1 v).2
    | objective => exact h.1.2.2
    | oddCut S => exact h.2 S hr
  · intro h
    refine ⟨(all_basic_iff ε w K x).mp ?_,?_⟩
    · intro r hr
      exact h r (basic_admissible r hr)
    · intro S hS
      exact h (.oddCut S) hS

theorem feasible_iff_rows (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (v : Fin (dimension n) → ℚ) :
    Feasible ε w K (decode v) ↔ ∀ r ∈ valid ε w K, r.Holds v := by
  rw [feasible_iff_labels]
  constructor
  · intro h r hr
    obtain ⟨c,hc,rfl⟩ := hr
    exact (row_holds ε w K c v).mpr (h c hc)
  · intro h c hc
    exact (row_holds ε w K c v).mp (h _ ⟨c,hc,rfl⟩)

def separate (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (v : Fin (dimension n) → ℚ) : Option (Row (dimension n)) :=
  (RationalMatchingSeparation.separate ε w K (decode v)).map (row ε w K)

theorem separate_none_iff (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (heven : Even n) (hn : 2 ≤ n) (v : Fin (dimension n) → ℚ) :
    separate ε w K v = none ↔ ∀ r ∈ valid ε w K, r.Holds v := by
  rw [separate,Option.map_eq_none_iff,
    RationalMatchingSeparation.separate_none_iff ε w K (decode v) heven hn,
    feasible_iff_rows]

theorem separate_some_spec (ε : ℚ) (w : Pair n → ℤ) (K : ℤ)
    (heven : Even n) (hn : 2 ≤ n) (v : Fin (dimension n) → ℚ)
    (r : Row (dimension n)) (hr : separate ε w K v = some r) :
    r ∈ valid ε w K ∧ r.bound < r.value v := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨ha,hbad⟩ := RationalMatchingSeparation.separate_some_row ε w K
    (decode v) heven hn c hc
  refine ⟨⟨c,ha,rfl⟩,?_⟩
  change bound ε K c < (row ε w K c).value v
  rw [row_value]
  exact hbad

end UnifiedPSD.MatchingSeparationRows
