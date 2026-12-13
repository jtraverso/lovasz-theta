# Two-prism loss and the approximation gap

These six CERTO specifications accompany the improved rounding estimate in Theorem 7.3. They use certo-math 0.40.0 and z3-solver 5.4.1.0. Five certificates replay through the real-arithmetic solver. The certificate for the fixed counting inequality replays through rational arithmetic.

| Specification | Universal statement checked |
|---|---|
| `distinct_rows.py` | If two columns have nonnegative squared residuals with sum at most $C<1/2$, the product of their residual norms is strictly less than $(1-C)/2$. |
| `total_prism.py` | Using the unique possible common row and the norm identity, the larger squared entry of each column is at least $1-C$. |
| `angular_chain.py` | For nonnegative unit pairs $(a,b)$, $(x,y)$, the inequality $a>b+\sqrt2 y$ implies $ax-by>1/\sqrt2$. |
| `angular_budget.py` | If $u,v\ge0$ and $u^2+v^2\le5/43$, then $(u+v)^2<1/2$ and $u^2+((1+\sqrt2)u+\sqrt2 v)^2\le8126/8127$. |
| `count_gap.py` | The fixed source deficiency $172/2925$ and local cutoff $5/43$ give relative loss at least $1/585$. |
| `count_family.py` | The incidence and loss inequalities imply a relative loss of at least $5\delta/172$ at cutoff $5/43$. |

The correspondence between frames, the interpretation of the colored graph and the external hardness premise belong to the mathematical proof. The source guarantees hardness for each fixed $0<\delta<1/17$. This external restriction is used only to choose the promise, so the counting certificate assumes only the incidence, degree, loss, and target relations. Letting it tend to $1/17$ gives hardness at each fixed relative loss strictly below $5/2924$. The explicit choice $172/2925$ is admissible because $17$ times $172$ equals $2924<2925$. The resulting relative bound $1/585$ also implies $1/600$.

To regenerate, lint and replay all six certificates, run `sh replay.sh` with `certo` on the executable path. To check an existing certificate, run `certo verify NAME.cert.json --spec NAME.py`.

The separate command `python check_six.py` reproduces the two independent kernel identities for the six-vector witness in Proposition 2.4, the outer-product determinant, the uniform-color probabilities and the rational constants of Theorem 7.3. Its expected output is in `check_six.txt`.
