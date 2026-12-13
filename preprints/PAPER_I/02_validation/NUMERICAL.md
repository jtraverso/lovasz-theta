# Paper I · Numerical checks for Preprint 1.0.1

All 47 numerical examples below passed. The checks used Python 3.12.16, NumPy 2.3.5, and SciPy 1.17.0. Exact statements and proofs are in the main manuscript. The separate Lean record identifies the formal claims.

| Experiment | Cases | Method | Results |
|---|---:|---|---|
| Diagonal perturbation radius | 15 | HiGHS linear program, compared with $1/(2m)$ | [CSV](diagonal-radius.csv) |
| Weighted fractional cover | 12 | HiGHS linear program and integer verification of the recovered half-integral cover | [CSV](fractional-cover.csv) |
| Cycles $C_3$ through $C_8$ | 6 | Test the common-diagonal primal witnesses at all 504 sign corners and the extremal dual slack for each cycle | [CSV](graph-families.csv) |
| $K_{2,q}$ and $K_{3,q}$ | 10 | Maximize the nuclear norm over all sign matrices, identifying column signs and permutations | [CSV](graph-families.csv) |
| Split and forest instances | 4 | Minimize the full reciprocal-coordinate program with all clique inequalities by SLSQP; compare to the stated value | [CSV](graph-families.csv) |

## Selected values

| Graph | Adaptive trace | Reserved trace |
|---|---:|---:|
| $C_5$ | 6.1803398875 | 6.1803398875 |
| $C_6$ | 6.9282032303 | 6.9282032303 |
| $K_2\vee\overline K_3$ | 8.9282032303 | 8.9282032303 |
| Split graph with clique $\{0,1,2\}$ and independent neighborhoods $\{0,1\},\{2\}$ | 8.3245553203 | 8.3245553203 |
| $K_{3,4}$ | 12.0000000000 | 12.0000000000 |
| $K_{3,5}$ | 13.2915026221 | 13.4164078650 |
| $K_{3,6}$ | 14.5558337351 | 14.6969384567 |

For the complete bipartite rows, the adaptive column is computed by singular-value decomposition. The reserved column evaluates the formula $2p\sqrt q$ in the range of Proposition 11.6. For split graphs, the one optimized objective supplies both columns by Corollary 11.2. The graph-family script uses an absolute tolerance of $10^{-8}$ except for the split example whose previously reported five-decimal value is compared to within $6\times10^{-6}$.

## Reproduction

From the Paper I distribution root:

~~~sh
python3 03_reproducibility/optimize_diagonal_radius.py
python3 03_reproducibility/optimize_fractional_cover.py
python3 03_reproducibility/check_graph_families.py
python3 03_reproducibility/verify_frozen_lean.py
~~~
