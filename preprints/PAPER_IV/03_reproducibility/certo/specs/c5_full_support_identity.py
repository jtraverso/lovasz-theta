from fractions import Fraction
from certo import IdealSpec
from certo.polynomials import Poly

variables=['a','b','c','d','e','m','F']
a,b,c,d,e,m,F=[Poly.var(tuple(variables),n) for n in variables]
z=[a,b,c,d,e]
total=sum(z)
pair_sum=sum(z[i]*z[(i+2)%5] for i in range(5))
rhs=(m-1)**2+sum(t*t for t in z)+sum((z[i]+z[(i+1)%5])*(Fraction(1,2)-z[i]-z[(i+1)%5]) for i in range(5))

def spec():
    return IdealSpec(variables=variables,
        equations=[m-total,F-(1-total+2*pair_sum)],
        claim=F-rhs,cofactors=[-(m+total-2),1],
        title='C5 full-support SOS and adjacent-budget decomposition')
