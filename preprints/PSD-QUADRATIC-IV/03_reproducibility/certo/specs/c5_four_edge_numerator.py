from certo import NonnegSpec
from certo.polynomials import Poly

variables = ('a','b','c','d')
a,b,c,d = [Poly.var(variables,n) for n in variables]
x=1-b-c
U=x-a*(1-c)
V=x-d*(1-b)
W=1-3*b*c
F=x-a*(1-2*c)-d*(1-2*b)+2*a*d

def spec():
    return NonnegSpec(poly=x*F,
        box={n:(0,1) for n in variables},
        region=[('a',a),('b',b),('c',c),('d',d),('U',U),('V',V),('W',W)],
        multipliers={'U*V':1,'c*a*V':1,'b*d*U':1,'a*d*W':1},
        subdivide=0, products=3,
        title='C5 four-edge numerator as a sum of products of nonnegative slacks')
