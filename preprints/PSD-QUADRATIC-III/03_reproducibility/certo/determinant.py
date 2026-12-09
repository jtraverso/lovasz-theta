"""Cleared reconstruction determinant as a polynomial multiple of the radicand equation."""
from certo import IdealSpec
from z3 import Reals

def spec():
    a,b,s,t = Reals("a b s t")
    first, second = a+b*t, b+a*t
    determinant = s*s + 2*first*second*t - first*first - second*second - t*t*s*s
    return IdealSpec(variables=["a","b","s","t"], equations=[s*s-a*a-b*b-2*a*b*t],
                     claim=determinant, cofactors=[1-t*t], title="Reconstructed Gram determinant")
