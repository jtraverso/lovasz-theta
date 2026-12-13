from certo import NonnegSpec
from certo.polynomials import Poly

variables=('a','b','U','V')
a,b,U,V=[Poly.var(variables,n) for n in variables]
A=a+U; B=b+V
F=1-A-B+2*A*B-2*a*b

def spec():
    return NonnegSpec(poly=F,box={n:(0,1) for n in variables},
        region=[('rA',1-A),('rB',1-B),('extra',U-a),('b',b),('A',A),('V',V)],
        multipliers={'rA*rB':1,'extra*b':1,'A*V':1},
        subdivide=0,products=2,
        title='K2m private-column corner: exact nonnegative-product certificate')
