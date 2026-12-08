#!/usr/bin/env python3
"""Explore edge splits; numerical optimality is not a Lean premise.
Each rounded edge split is feasible exactly, as a rational certificate.
"""
import numpy as np
from scipy.optimize import minimize, linprog
from fractions import Fraction
import networkx as nx

def explore(G):
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    E = list(G.edges())
    m = len(E)
    deg = np.array([G.degree(i) for i in range(n)])
    A = np.zeros((m,n))
    for k,(i,j) in enumerate(E):
        A[k,i] = A[k,j] = -1
    lp = linprog(np.sqrt(deg),A_ub=A,b_ub=-np.ones(m),
                 bounds=(0,1),method="highs")
    assert lp.success
    def rows(x):
        W=np.zeros((n,n))
        for k,(i,j) in enumerate(E):
            W[i,j]=x[k]; W[j,i]=1-x[k]
        return np.sum(W*W,axis=1)
    def cons(x): return x[m:]**2-rows(x[:m])
    x0=np.r_[np.full(m,.5),np.sqrt(deg)/2+.001]
    res=minimize(lambda x:np.sum(x[m:]),x0,
                 bounds=[(0,1)]*m+[(0,None)]*n,
                 constraints=[{"type":"ineq","fun":cons}],
                 method="SLSQP",options={"ftol":1e-11,"maxiter":1000})
    # Feasible split independently of SLSQP's epigraph convergence.
    cert=[Fraction(float(np.clip(x,0,1))).limit_denominator(1000000)
          for x in res.x[:m]]
    assert all(0<=x<=1 and x+(1-x)==1 for x in cert)
    factor=2*np.sum(np.sqrt(rows([float(x) for x in cert])))
    print(n,m,2*m,2*lp.fun,factor,res.success)
    print("split",[(i,j,str(x)) for (i,j),x in zip(E,cert)])

if __name__=="__main__":
    for G in [nx.star_graph(9),nx.path_graph(4),nx.path_graph(10),
              nx.complete_bipartite_graph(2,8),nx.complete_bipartite_graph(4,4),
              nx.cycle_graph(5),nx.balanced_tree(2,3),nx.grid_2d_graph(3,4)]:
        explore(G)
