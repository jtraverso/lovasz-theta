# Paper IV: sharper common-denominator bounds

## Verified scope

`ScaleOptimizationAudit` passes strict Lean compilation and the permitted-axiom
audit. Its dependency closure contains 600 local modules. The 19 additional
interfaces comprise 16 theorems and three definitions; these counts are separate
from the historical inventory. The full manuscript audit and exhaustive export
have their own gates. No publication action is part of this change.

The same concrete optimizer, local rational values, common-denominator table,
and common denominator are used. Existing declarations are preserved. Only
stronger bounds and their public proof interfaces are added.

## Mathematical improvement

For a book with hubs a and b, let ell be the number of leaves and e its number
of edges. The two auxiliary parent-state candidate tables use a as their parent.
Their union is contained in the one table of hub subsets and at most two leaves.
Consequently the number of value constants is at most

```
C = 4 * (1 + ell + choose(ell, 2))
e = 2 * ell + 1
2 * C = e^2 + 7
```

This count concerns candidate combinations, not distinct rational values.
The auxiliary parent is only used for the denominator analysis: the execution
parent and the actual dynamic-programming recurrence are unchanged. The same
edge formula includes the single-edge book B_0 when selected by the book model.

Let m be the number of original edges and let

```
T = m + sum(selected book blocks B, C_B).
```

The canonical blocks partition the edges. Pointwise `2*C_B <= e_B^2 + 7*e_B`,
and the sum of squared block edge counts is at most m^2. Therefore

```
2*T <= m^2 + 9*m.
```

Every input or local value constant has the existing bit bound `64*(L+1)`.
For the same positive common denominator D this gives

```
0 < D <= 2^(64*(L+1)*T) <= 2^(32*(L+1)*(m^2+9*m)).
```

Every rational value in the actual optimizer execution trace has denominator
dividing D and denominator binary length at most `32*(L+1)*(m^2+9*m)+1`.
The same statement holds for the optimizer's returned optimum. If every book
block has at most k edges, the additional bound is `T <= m + 4*k*m`.

The leading quadratic coefficient in the denominator exponent is reduced by
a factor of 64 from the previous bound. This is an arithmetic height improvement,
not a claim of a factor-64 speedup. Existing conservative numerator, modified
weight, and output-height proofs remain valid without alteration.

## Public interfaces

| Statement | Lean interface |
|---|---|
| Hub-parent tables share one candidate family | `UnifiedPSD.BookValueScale.hub_candidate_union_card` |
| Local constant count | `UnifiedPSD.BookValueScale.constants_card_sharp` |
| Exact book edge count | `UnifiedPSD.GraphBlockEdgeBudget.book_edges_card` |
| Global candidate budget | `UnifiedPSD.ConcreteGraphScale.candidateBudget_double_le` |
| Bounded book size | `UnifiedPSD.ConcreteGraphScale.candidateBudget_bounded_books` |
| Common denominator | `UnifiedPSD.ConcreteGraphScale.denominator_budget_sharp` |
| Actual execution trace | `UnifiedPSD.ConcreteGraphExecutionScale.trace_uniform_denominator_sharp` |
| Returned optimum | `UnifiedPSD.ConcreteGraphExecutionScale.optimize_value_denominator_sharp` |

Exact types, axiom sets, source hashes, object hashes, and compiler receipts are
linked from `OPTIMIZATION-RECOVERY-RECEIPT-20261212.json` and
`OPTIMIZATION-ENDPOINTS-20261212.json`.
