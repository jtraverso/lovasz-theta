/-
  Emitted by certo 0.40.0 from a ideal certificate.
  digest 641831c4ab29888e
  source /workspace/scratch/39dee16d8649/round-locality-20261210/certificates/proofs/c5_four_edge_identity.json (certificate 641831c4ab29888e)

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
theorem c5_four_edge_identity_certificate {R : Type*} [CommRing R] (a b c d x u v F : R)
    (h0 : b + c + x + (-1 : R) = 0)
    (h1 : (-1 : R) * a * c + a + (-1 : R) * x + u = 0)
    (h2 : (-1 : R) * b * d + d + (-1 : R) * x + v = 0)
    (h3 : (-2 : R) * a * c + (-2 : R) * a * d + a + (-2 : R) * b * d + d + (-1 : R) * x + F = 0)
    : 3 * a * b * c * d + (-1 : R) * a * c * v + (-1 : R) * a * d + (-1 : R) * b * d * u + x * F + (-1 : R) * u * v = 0 := by
  linear_combination (2 * a * d) * h0 + (2 * a * c + 2 * a * d + (-1 : R) * a + (-1 : R) * F) * h1 + ((-1 : R) * a * c + (-1 : R) * u) * h2 + ((-1 : R) * a * c + a + u) * h3


