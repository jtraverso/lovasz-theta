from certo import SOSSpec
from certo.polynomials import Poly

variables = ['a','b','c','d','e']
z = [Poly.var(tuple(variables),n) for n in variables]
m=sum(z)

def spec():
    return SOSSpec(variables=variables,poly=(m-1)**2+sum(v*v for v in z),
        title='C5 full-support decomposition: global sum-of-squares core')
