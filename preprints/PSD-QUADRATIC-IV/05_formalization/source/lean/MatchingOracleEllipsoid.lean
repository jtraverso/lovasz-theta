import MatchingSeparationRows
import OracleEllipsoid

/-! The rational ellipsoid instantiated with the actual matching
separation program. Its inputs contain no supplied separation oracle. -/

namespace UnifiedPSD.MatchingOracleEllipsoid

open OAI.BinaryMatching OAI.MetricKMedianRecovery.RationalLinearFeasibility
open RationalMatchingCoordinates

variable {n : ℕ}

def constraints (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 2 ≤ n) :
    OracleEllipsoid.Constraints (dimension n) where
  valid := MatchingSeparationRows.valid ε w K
  separate := MatchingSeparationRows.separate ε w K
  none_iff := MatchingSeparationRows.separate_none_iff ε w K heven hn
  some_spec := MatchingSeparationRows.separate_some_spec ε w K heven hn

def solve (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 2 ≤ n)
    (R : ℚ) (p s : ℕ) : Option (Fin (dimension n) → ℚ) :=
  OracleEllipsoid.weakSolve (constraints ε w K heven hn) R p s

theorem solve_sound (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 2 ≤ n)
    (R : ℚ) (p s : ℕ) (v : Fin (dimension n) → ℚ)
    (hv : solve ε w K heven hn R p s = some v) :
    RationalMatchingSeparation.Feasible ε w K (decode v) := by
  apply (MatchingSeparationRows.feasible_iff_rows ε w K v).mpr
  exact OracleEllipsoid.weakSolve_sound (constraints ε w K heven hn) R p s v hv

theorem solve_rows_sound (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (heven : Even n) (hn : 2 ≤ n)
    (R : ℚ) (p s : ℕ) (v : Fin (dimension n) → ℚ)
    (hv : solve ε w K heven hn R p s = some v) :
    ∀ r ∈ MatchingSeparationRows.valid ε w K, r.Holds v :=
  OracleEllipsoid.weakSolve_sound (constraints ε w K heven hn) R p s v hv

end UnifiedPSD.MatchingOracleEllipsoid
