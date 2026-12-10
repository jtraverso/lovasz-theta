/-
  Emitted by certo 0.40.0 from a ideal certificate.
  digest 5ceaa437672120be
  source /workspace/scratch/39dee16d8649/round-locality-20261210/certificates/proofs/c5_full_support_identity.json (certificate 5ceaa437672120be)

  What this file is: the STATEMENTS, the data, and the proof steps certo
  established, transcribed. What it is not: a proof that certo is right.
  Nothing here is left open: every statement is closed by a tactic that
  DECIDES the fragment its goal lives in.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs



set_option linter.unusedVariables false in
/-- The claim is in the ideal of the hypotheses: it is their combination with the certificate's cofactors, an identity in every commutative ring (the coefficients are integers). `linear_combination` checks it with `ring1`; nothing is searched. -/
theorem c5_full_support_identity_certificate {R : Type*} [CommRing R] (a b c d e m F : R)
    (h0 : (-1 : R) * a + (-1 : R) * b + (-1 : R) * c + (-1 : R) * d + (-1 : R) * e + m = 0)
    (h1 : (-2 : R) * a * c + (-2 : R) * a * d + a + (-2 : R) * b * d + (-2 : R) * b * e + b + (-2 : R) * c * e + c + d + e + F + (-1 : R) = 0)
    : a^2 + 2 * a * b + 2 * a * e + (-1 : R) * a + b^2 + 2 * b * c + (-1 : R) * b + c^2 + 2 * c * d + (-1 : R) * c + d^2 + 2 * d * e + (-1 : R) * d + e^2 + (-1 : R) * e + (-1 : R) * m^2 + 2 * m + F + (-1 : R) = 0 := by
  linear_combination ((-1 : R) * a + (-1 : R) * b + (-1 : R) * c + (-1 : R) * d + (-1 : R) * e + (-1 : R) * m + 2) * h0 + (1) * h1


