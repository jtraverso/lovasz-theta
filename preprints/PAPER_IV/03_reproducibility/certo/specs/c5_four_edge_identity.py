from certo import IdealSpec
from certo.polynomials import Poly

variables=['a','b','c','d','x','u','v','F']
a,b,c,d,x,u,v,F=[Poly.var(tuple(variables),n) for n in variables]

def spec():
    return IdealSpec(variables=variables,
        equations=[x-(1-b-c),u-(x-a*(1-c)),v-(x-d*(1-b)),
                   F-(x-a*(1-2*c)-d*(1-2*b)+2*a*d)],
        claim=x*F-u*v-a*c*v-b*d*u-a*d*(1-3*b*c),
        eliminate_linear=True,
        title='C5 four-edge gap identity from its exact definitions')
