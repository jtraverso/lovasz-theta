from fractions import Fraction
from certo import NonnegSpec
from certo.polynomials import Poly

variables = ('a','b','c','d','e')
z = [Poly.var(variables,n) for n in variables]
m=sum(z)
F=1-m+2*sum(z[i]*z[(i+2)%5] for i in range(5))

def spec():
    return NonnegSpec(poly=F,
        box={n:(0,Fraction(1,2)) for n in variables},
        subdivide=0,
        title='C5 full-support Poisson inequality on the entire half cube')
