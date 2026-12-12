import BinaryPairCoordinates
import MatchingSeparationRows

/-! # The shared binary context of the exact matching separator

The order is unary; all weights, the relaxation parameter and the target are
canonical rational binary words. Coordinate order is the existing explicit
`coordinateEquiv`, shared by the separator and ellipsoid machine.
-/

namespace UnifiedPSD.BinaryMatchingContext

open OAI.BinaryMatching RationalMatchingCoordinates
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations

abbrev Word := List Bool
variable {n : ℕ}

def code (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) : Word :=
  pairBits (List.replicate n true, pairBits (RationalMatrix.rowEncode (fun i => (w (coordinateEquiv n i) : ℚ)),
    pairBits (BinaryRational.encode ε, BinaryRational.encode (K : ℚ))))

def order : Word → Word := extractPrefix
def weights : Word → Word := extractPrefix ∘ discardPrefix
def epsilon : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix
def target : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix
noncomputable def order_computes : PolyComputes order := extractPrefix_computes
noncomputable def weights_computes : PolyComputes weights := discardPrefix_computes.comp extractPrefix_computes
noncomputable def epsilon_computes : PolyComputes epsilon :=
  (discardPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def target_computes : PolyComputes target :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes

@[simp] theorem order_code (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    order (code ε w K) = List.replicate n true := by simp [order, code]
@[simp] theorem weights_code (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    weights (code ε w K) = RationalMatrix.rowEncode (fun i => (w (coordinateEquiv n i) : ℚ)) := by
  simp [weights, code]
@[simp] theorem epsilon_code (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    epsilon (code ε w K) = BinaryRational.encode ε := by simp [epsilon, code]
@[simp] theorem target_code (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) :
    target (code ε w K) = BinaryRational.encode (K : ℚ) := by simp [target, code]

end UnifiedPSD.BinaryMatchingContext
