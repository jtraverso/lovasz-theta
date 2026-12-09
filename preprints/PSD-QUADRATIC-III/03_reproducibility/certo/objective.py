"""Cleared reconstructed support identity uses the radicand, irrespective of scalar signs."""
from certo import IdealSpec
from z3 import Reals

def spec():
    a,b,c,s,t = Reals("a b c s t")
    return IdealSpec(variables=["a","b","c","s","t"], equations=[s*s-a*a-b*b-2*a*b*t],
                     claim=a*(a+b*t)+b*(b+a*t)+c*t*s-(s+c*t)*s,
                     cofactors=[-1], title="Reconstructed objective")
