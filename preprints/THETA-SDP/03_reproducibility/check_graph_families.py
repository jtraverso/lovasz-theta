#!/usr/bin/env python3
"""Numerical checks of the graph-family formulas in Section 11 of Paper I."""
import csv
from itertools import combinations_with_replacement, product
from math import cos, pi, sqrt
import sys

import numpy as np
from scipy.optimize import minimize

ATOL = 1e-8


def near(value, target, tol=ATOL):
    if abs(value - target) > tol:
        raise ArithmeticError(f"{value} differs from {target} (tolerance {tol})")


def cycle(n):
    """Gram witnesses at every corner and a sparse dual lower certificate."""
    c = cos(pi / n)
    angles = np.arange(n) * pi / n
    u = np.column_stack((np.cos(angles), np.sin(angles))) / sqrt(c)
    negative = u @ u.T
    positive = np.ones((n, n)) + (1 / c - 1) * np.eye(n)
    for signs in product((-1, 1), repeat=n):
        switch = np.r_[1, np.cumprod(signs[:-1])]
        base = positive if np.prod(signs) > 0 else negative
        gram = switch[:, None] * base * switch[None, :]
        near(np.max(np.abs(gram[np.arange(n), (np.arange(n) + 1) % n] - signs)), 0)
        near(np.max(np.abs(gram.diagonal() - 1 / c)), 0)
        assert np.linalg.eigvalsh(gram)[0] >= -ATOL
    adjacency = np.zeros((n, n))
    for i in range(n):
        j = (i + 1) % n
        adjacency[i, j] = adjacency[j, i] = 1 if i < n - 1 else -1
    near(np.linalg.eigvalsh(adjacency)[-1], 2 * c)
    dual = np.eye(n) - adjacency / (2 * c)
    assert np.linalg.eigvalsh(dual)[0] >= -ATOL
    near(np.sum(dual * negative), 0)
    return ("cycle", f"C{n}", 2**n, float(np.trace(negative)), n / c)


def bipartite(p, q):
    """Enumerate all Gram matrices modulo column signs and permutations."""
    columns = np.array([(1, *signs) for signs in product((-1, 1), repeat=p - 1)])
    maximum, examined = 0.0, 0
    for indices in combinations_with_replacement(range(len(columns)), q):
        mat = columns[list(indices)].T
        numerical = np.linalg.svd(mat, compute_uv=False)
        maximum = max(maximum, 2 * numerical.sum())
        examined += 1
    if p == 2:
        target = 2 * (sqrt(2 * (q // 2)) + sqrt(2 * ((q + 1) // 2)))
    else:
        target = {4: 12., 5: 2 * (4 + sqrt(7)), 6: 2 * (2 + sqrt(6) + sqrt(8))}[q]
    near(maximum, target)
    return ("nuclear maximum", f"K{p},{q}", examined, maximum, 2 * p * sqrt(q))


def split(k, neighborhoods, target, name, tol=ATOL):
    """Numerically minimize the full reciprocal program over all vertices."""
    n = k + len(neighborhoods)
    cliques = [tuple(range(k))] + [tuple(neigh) + (k + j,) for j, neigh in enumerate(neighborhoods)]
    incidence = np.zeros((len(cliques), n))
    for row, clique in enumerate(cliques):
        incidence[row, list(clique)] = 1.
    res = minimize(lambda x: np.sum(1 / x - 1), np.full(n, 1 / (k + 2)),
                   jac=lambda x: -1 / x**2, method="SLSQP", bounds=[(1e-9, 1.)] * n,
                   constraints=[{"type": "ineq", "fun": lambda x: 1 - incidence @ x,
                                 "jac": lambda x: -incidence}],
                   options={"ftol": 1e-11, "maxiter": 1000})
    assert res.success, res.message
    assert np.max(incidence @ res.x - 1) <= ATOL
    near(res.fun, target, tol)
    return ("reciprocal clique program", name, len(cliques), res.fun, res.fun)


def main():
    report = [cycle(n) for n in range(3, 9)]
    report.extend(bipartite(2, q) for q in range(2, 9))
    report.extend(bipartite(3, q) for q in (4, 5, 6))
    report.append(split(2, [(0, 1)] * 3, 2 + 4 * sqrt(3), "K2 join independent 3"))
    report.append(split(3, [(0, 1), (2,)], 8.32456, "split {01},{2}", 6e-6))
    report.append(split(2, [(0,), (1,)], 4., "P4"))
    report.append(split(1, [(0,)] * 3, 2 * sqrt(3), "K1,3"))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("test", "graph", "corners_patterns_or_clique_rows", "adaptive", "reserved"))
    for test, graph, count, adaptive, reserved in report:
        writer.writerow((test, graph, count, f"{adaptive:.10f}", f"{reserved:.10f}"))


if __name__ == "__main__":
    main()
