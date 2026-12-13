# Scalar certificates

These specifications use certo-math 0.40.0 (build df0ec25178a6a5fd4a26a815d05042503820aa54) and z3-solver 5.4.1.0. Each specification passed the CERTO linter. The .cert.json files contain the certificates. The .run.json and .verify.json files record their production and replay.

| Specification | Claim | Verification |
|---|---|---|
| determinant.py | The cleared Gram determinant equals the radicand equation times 1 − t². | Exact polynomial cofactor |
| objective.py | The cleared support objective equals minus the radicand equation after subtracting its claimed value. | Exact polynomial cofactor |
| value.py | For weights (1,1,−1), the loss in the full triangle state after optimizing the first vector is (s−1)²/4. | Exact polynomial cofactor |
| endpoint.py | For q ≥ 0, l ≤ s ≤ u and 1 + q(l+u) ≥ 0, the score at u is at least the score at s. | Solver replay of the inequality and independent hypothesis audit |

On a nondegenerate interval with q ≥ 0, the secant condition is also necessary for u to maximize the score: take s = l and divide by u−l. If l=u, the interval has a single point. The triangle application has l ≥ 0, so its secant condition holds automatically. The hypothesis audit contains four rational counterexamples, one for each hypothesis omitted from the general inequality.

Run these commands from this directory.

```sh
for n in determinant objective value; do
  certo verify "$n.cert.json" --spec "$n.py"
done
certo verify endpoint.cert.json --spec endpoint.py
certo verify endpoint-proof.cert.json --spec endpoint.py
```
