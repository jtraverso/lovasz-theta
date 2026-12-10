from certo import SOSSpec
from certo.polynomials import Poly

variables = ['u','v','w','a','b']
u,v,w,a,b = [Poly.var(tuple(variables), n) for n in variables]

def spec():
    return SOSSpec(variables=variables, poly=2*u*u+(a*v)**2+(b*w)**2,
                   title='House weighted SOS after nonnegative weights are squares')
