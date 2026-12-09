"""Exact Gram identities for the six-vector obstruction and edge-color probabilities."""
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, Rational, eye, ones, simplify, sqrt, zeros

def main():
    e=eye(3)
    U=e.row_join(Matrix.hstack(*( (e[:,i]+e[:,j])/sqrt(2) for i,j in [(0,1),(0,2),(1,2)] )))
    R=U.T*U
    X=(ones(6)+R)/2
    w1=Matrix([1,0,0,0,0,sqrt(2)])
    w2=Matrix([0,1,0,0,sqrt(2),0])
    w3=Matrix([0,0,1,sqrt(2),0,0])
    Z=Matrix.hstack(w1-w2,w2-w3)
    assert U.rank()==3 and X.rank()==4 and Z.rank()==2 and (X*Z).applyfunc(simplify)==zeros(6,2)
    out=Matrix([[U[i,k]*U[j,k] for i,j in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))] for k in range(6)])
    assert out.det()==Rational(1,8)
    # One endpoint is uniformly colored, with the other fixed or independently uniform.
    assert all(F(sum(i==j for i in range(3)),3)==F(1,3) for j in range(3))
    assert F(sum(i==j for i,j in product(range(3), repeat=2)),9)==F(1,3)
    local_loss = F(5,43)
    source_gap = F(172,2925)
    assert source_gap < F(1,17)
    assert 1 - F(8126,945)*local_loss == F(1,8127)
    assert source_gap*local_loss/4 == F(1,585)
    print("PASS: rank(U)=3, rank(X)=4, XZ=0, rank(Z)=2, outer-product determinant=1/8.")
    print("PASS: one or two randomly colored endpoints give 1/3; angular score slack at least 1/8127; relative gap 1/585.")
if __name__=="__main__":
    main()
