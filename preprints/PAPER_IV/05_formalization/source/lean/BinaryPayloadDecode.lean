import BinaryGraphMask

/-! # Typed interpretation of rational matrix and vertex-mask output words -/

namespace UnifiedPSD.BinaryPayloadDecode
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryFiniteBool BinaryGraphMask

noncomputable def matrix (n : ℕ) (x : Word) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => BinaryRational.decode (RationalMatrix.getEntry (pairBits (pairBits (x,i.val.bits),j.val.bits)))

theorem matrix_encode {n : ℕ} (A : Fin n → Fin n → ℚ) : matrix n (RationalMatrix.encode A) = A := by
  funext i j
  exact (congrArg BinaryRational.decode (RationalMatrix.getEntry_encode A i j)).trans
    (BinaryRational.decode_encode (A i j))

noncomputable def mask (n : ℕ) (x : Word) : Finset (Fin n) :=
  Finset.univ.filter (fun v => member (pairBits (x,v.val.bits)))

theorem mask_encode {n : ℕ} (S : Finset (Fin n)) : mask n (maskCode S) = S := by
  ext v
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,member_maskCode,decide_eq_true_eq]

end UnifiedPSD.BinaryPayloadDecode
