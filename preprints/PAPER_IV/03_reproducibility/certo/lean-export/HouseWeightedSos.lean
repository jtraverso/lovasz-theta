/-
  Emitted by certo 0.40.0 from a ideal certificate.
  digest 23ec8ef94fdf12d7
  source /workspace/scratch/39dee16d8649/round-locality-20261210/certificates/proofs/house_weighted_sos_identity.json (certificate 23ec8ef94fdf12d7)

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
theorem house_weighted_sos_identity_certificate {R : Type*} [CommRing R] (p q b h : R)
    (h0 : h^2 + (-2 : R) = 0)
    (h1 : (-1 : R) * p^2 * q^2 + p^2 * q + p * q^2 + (-1 : R) * p * q + b^2 = 0)
    : 2 * p^2 * q^2 + (-2 : R) * p^2 * q + (-2 : R) * p * q^2 + 2 * p * q + (-9 : R) * p * h^2 + 18 * p + (-9 : R) * q * h^2 + 18 * q + (-2 : R) * b^2 = 0 := by
  linear_combination ((-9 : R) * p + (-9 : R) * q) * h0 + ((-2 : R)) * h1


