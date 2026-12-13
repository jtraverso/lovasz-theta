#!/usr/bin/env python3
"""Explore the weighted fractional vertex-cover LP.

The objective has nonnegative coefficients. Replacing u_i by min(u_i, 1)
preserves u_i + u_j >= 1 on every edge and cannot increase the objective.
Thus the upper bound 1 preserves the optimal value. Each reported cover
is checked for feasibility after the half-integral coordinates are recovered.
"""
import numpy as np
from scipy.optimize import linprog

print("n,graph,old_factor,row_factor,cover_factor,gain")
for n in (4,10,30,100):
    graphs = {"star": [(0,i) for i in range(1,n)],
              "path": [(i,i+1) for i in range(n-1)],
              "cycle": [(i,(i+1)%n) for i in range(n)]}
    for name, edges in graphs.items():
        degree=np.zeros(n)
        M=np.zeros((len(edges),n))
        for k,(i,j) in enumerate(edges):
            degree[i]+=1
            degree[j]+=1
            M[k,i]=M[k,j]=-1
        result=linprog(np.sqrt(degree), A_ub=M,
                       b_ub=-np.ones(len(edges)), bounds=(0,1), method="highs")
        assert result.success
        # A half-integral feasible solution can be checked exactly.
        cover2=np.rint(2*result.x).astype(int)
        assert np.max(np.abs(cover2/2-result.x))<1e-8
        assert np.min(cover2)>=0
        assert all(cover2[i]+cover2[j]>=2 for i,j in edges)
        factor=float(cover2 @ np.sqrt(degree))
        print(f"{n},{name},{degree.sum():.12g},{np.sqrt(degree).sum():.12g},{factor:.12g},{degree.sum()/factor:.12g}")
