import BinaryMatrixTransform
import OAI.Combinatorics.KMedianRecovery.Recovery.Pack8

/-! # Verified binary arithmetic used by capacity scaling

The precision exponent is supplied by a unary ruler. Its power of two, integer
capacity division, zero matrix and doubled flow matrix are all assembled by
verified bit machines, including every matrix entry and index.
-/

namespace UnifiedPSD.BinaryScalingArithmetic

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open BinaryMatrixTransform (Word)

attribute [local irreducible] BoundedIteration.run BinaryMatrixTransform.run

def doubleNat (x : Word) : Word := (2 * value x).bits
noncomputable def doubleNat_computes : PolyComputes doubleNat := by
  have h := NatOps.mul (const_computes (2 : ℕ).bits) id_computes
  unfold doubleNat
  simpa only [id_eq, value_bits] using h

theorem doubleNat_iter (j : ℕ) : doubleNat^[j] (1 : ℕ).bits = (2 ^ j).bits := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp only [doubleNat, value_bits, pow_succ']

theorem power_length (j : ℕ) : (2 ^ j).bits.length ≤ j + 1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega)

noncomputable def twoPower (x : Word) : Word :=
  BoundedIteration.run doubleNat
    (pairBits (x, pairBits (UnaryResources.cap.word x, (1 : ℕ).bits)))
noncomputable def twoPower_computes : PolyComputes twoPower :=
  (id_computes.pair (UnaryResources.cap.computes.pair (const_computes (1 : ℕ).bits))).comp
    (BoundedIteration.run_computes doubleNat_computes)

theorem twoPower_eq (x : Word) : twoPower x = (2 ^ x.length).bits := by
  unfold twoPower
  rw [BoundedIteration.run_eq, doubleNat_iter]
  intro j hj
  rw [doubleNat_iter, UnaryResources.cap_length]
  exact (power_length j).trans (by omega)

noncomputable def divideEntry (x : Word) : Word := BinaryRational.encode
  (((⌊BinaryRational.decode (BinaryMatrixTransform.entry x) /
    (value (BinaryMatrixTransform.context x) : ℚ)⌋ : ℤ) : ℚ))
noncomputable def divideEntry_computes : PolyComputes divideEntry :=
  RatOps.floor (RatOps.div (RatOps.ofWords BinaryMatrixTransform.entry_computes)
    (RatOps.nat BinaryMatrixTransform.context_computes))

noncomputable def divideMatrix : Word → Word := BinaryMatrixTransform.run divideEntry
noncomputable def divideMatrix_computes : PolyComputes divideMatrix :=
  BinaryMatrixTransform.run_computes divideEntry_computes

theorem divideMatrix_pack {n : ℕ} (d : ℕ) (c : Fin n → Fin n → ℕ) :
    divideMatrix (pairBits (d.bits, RationalMatrix.encode (fun i j => (c i j : ℚ)))) =
      RationalMatrix.encode (fun i j => ((c i j / d : ℕ) : ℚ)) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [divideEntry, BinaryMatrixTransform.entry_callback,
    BinaryMatrixTransform.context_callback, BinaryRational.decode_encode, value_bits,
    Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat, Int.cast_natCast]

noncomputable def doubleEntry (x : Word) : Word :=
  BinaryRational.encode (2 * BinaryRational.decode (BinaryMatrixTransform.entry x))
noncomputable def doubleEntry_computes : PolyComputes doubleEntry :=
  RatOps.mul (RatOps.const 2) (RatOps.ofWords BinaryMatrixTransform.entry_computes)

noncomputable def doubleMatrix (x : Word) : Word :=
  BinaryMatrixTransform.run doubleEntry (pairBits ([], x))
noncomputable def doubleMatrix_computes : PolyComputes doubleMatrix :=
  ((const_computes []).pair id_computes).comp (BinaryMatrixTransform.run_computes doubleEntry_computes)

theorem doubleMatrix_encode {n : ℕ} (b : Fin n → Fin n → ℚ) :
    doubleMatrix (RationalMatrix.encode b) = RationalMatrix.encode (fun i j => 2 * b i j) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [doubleEntry, BinaryMatrixTransform.entry_callback, BinaryRational.decode_encode]

noncomputable def zeroMatrix (x : Word) : Word :=
  BinaryMatrixTransform.run (fun _ => BinaryRational.encode 0) (pairBits ([], x))
noncomputable def zeroMatrix_computes : PolyComputes zeroMatrix :=
  ((const_computes []).pair id_computes).comp
    (BinaryMatrixTransform.run_computes (const_computes (BinaryRational.encode 0)))

theorem zeroMatrix_encode {n : ℕ} (b : Fin n → Fin n → ℚ) :
    zeroMatrix (RationalMatrix.encode b) = RationalMatrix.encode (fun _ _ : Fin n => (0 : ℚ)) := by
  exact BinaryMatrixTransform.run_pack _ [] b _ (fun _ _ => rfl)

end UnifiedPSD.BinaryScalingArithmetic
