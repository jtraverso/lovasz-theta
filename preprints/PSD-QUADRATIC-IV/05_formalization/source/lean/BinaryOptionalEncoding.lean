import BinaryPairCoordinates
import OptionalMatchingAlgorithm
import OAI.Combinatorics.KMedianRecovery.Encoding.Words

/-! # Shared symmetric matrix encoding for optional matching

The edge mask is a zero-one symmetric matrix, the signed integer weights
are encoded as rational entries, and every diagonal entry is zero. The
threshold is a natural binary word. This is the common interface between
bisection/recovery and the optional-to-perfect decision reduction.
-/

namespace UnifiedPSD.BinaryOptionalEncoding
open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations

abbrev Word := List Bool
variable {n : ℕ}

def pairMatrix (w : Pair n → ℚ) (i j : Fin n) : ℚ :=
  if h : i < j then w ⟨(i,j),h⟩ else if h : j < i then w ⟨(j,i),h⟩ else 0

theorem pairMatrix_at (w : Pair n → ℚ) (e : Pair n) : pairMatrix w e.val.1 e.val.2 = w e := by
  simp only [pairMatrix,dite_eq_left e.property]

theorem pairMatrix_diag (w : Pair n → ℚ) (i : Fin n) : pairMatrix w i i = 0 := by
  simp only [pairMatrix,lt_self_iff_false,dite_false]

theorem pairMatrix_symm (w : Pair n → ℚ) (i j : Fin n) : pairMatrix w i j = pairMatrix w j i := by
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp only [pairMatrix,dite_eq_left hij,dite_eq_right hji]
  · by_cases hji : j < i
    · simp only [pairMatrix,dite_eq_right hij,dite_eq_left hji]
    · simp only [pairMatrix,dite_eq_right hij,dite_eq_right hji]

def maskMatrix (A : Finset (Pair n)) : Matrix (Fin n) (Fin n) ℚ :=
  pairMatrix (fun e => if e ∈ A then 1 else 0)

def weightMatrix (w : Pair n → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  pairMatrix (fun e => (w e : ℚ))

@[simp] theorem maskMatrix_at (A : Finset (Pair n)) (e : Pair n) :
    maskMatrix A e.val.1 e.val.2 = if e ∈ A then 1 else 0 := pairMatrix_at _ e

@[simp] theorem weightMatrix_at (w : Pair n → ℤ) (e : Pair n) :
    weightMatrix w e.val.1 e.val.2 = (w e : ℚ) := pairMatrix_at _ e

def context (A : Finset (Pair n)) (w : Pair n → ℤ) : Word :=
  pairBits (RationalMatrix.encode (maskMatrix A),RationalMatrix.encode (weightMatrix w))

def thresholdInput (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ) : Word :=
  pairBits (context A w,k.bits)

def ThresholdContract (test : Word → Word) : Prop :=
  ∀ (n : ℕ) (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ),
    test (thresholdInput A w k) = [OptionalMatchingValue.decideThreshold A w (k : ℤ)]

end UnifiedPSD.BinaryOptionalEncoding
