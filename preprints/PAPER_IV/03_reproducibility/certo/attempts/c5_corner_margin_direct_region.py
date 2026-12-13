from certo import NonnegSpec
from certo.polynomials import Poly

variables = ('b','c')
b,c = [Poly.var(variables,n) for n in variables]

def spec():
    return NonnegSpec(poly=1-3*b*c, box={'b':(0,1),'c':(0,1)},
        region=[('budget',1-b-c)], subdivide=8,
        title='C5 four-edge certificate: 1-3bc is nonnegative on b+c<=1')
