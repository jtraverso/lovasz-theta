from fractions import Fraction
from certo import NonnegSpec
from certo.polynomials import Poly

variables = ('s','delta')
s,delta = [Poly.var(variables,n) for n in variables]

def spec():
    # s=b+c, delta=b-c. For b,c>=0 and b+c<=1 these ranges hold.
    # This polynomial equals (1-3bc)-1/4. No singular substitution occurs.
    return NonnegSpec(poly=Fraction(3,4)*(1-s*s+delta*delta),
        box={'s':(0,1),'delta':(-1,1)},subdivide=4,
        title='C5 corner margin: 1-3bc >= 1/4 via s=b+c, delta=b-c')
