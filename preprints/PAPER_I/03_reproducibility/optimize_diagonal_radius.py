#!/usr/bin/env python3
"""Numerical exploration only; the exact budget theorem is in OptimizedBoxes.lean."""
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

def examples(n):
    yield "complete", list(combinations(range(n), 2))
    yield "star", [(0, i) for i in range(1, n)]
    yield "path", [(i, i+1) for i in range(n-1)]
    yield "matching", [(i, i+1) for i in range(0, n-1, 2)]
    yield "cycle", [(i, (i+1)%n) for i in range(n)]

print("n,graph,m,scalar_radius,lp_radius,exact_radius,gain")
for n in (4,10,30):
    for name, edges in examples(n):
        A=np.zeros((n,n))
        for i,j in edges:
            A[i,j]=A[j,i]=1
        d=A.sum(axis=1)
        m=len(edges)
        result=linprog([0]*n+[-1], A_ub=np.column_stack([-np.eye(n),d]),
                       b_ub=np.zeros(n), A_eq=[[1]*n+[0]], b_eq=[1],
                       bounds=(0,None),method="highs")
        assert result.success
        rho=np.linalg.eigvalsh(A)[-1]
        exact=1/(2*m)
        assert abs(result.x[-1]-exact)<1e-10
        scalar=1/(n*rho)
        print(f"{n},{name},{m},{scalar:.12g},{result.x[-1]:.12g},{exact:.12g},{exact/scalar:.12g}")
