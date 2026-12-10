from certo import IdealSpec
from certo.polynomials import Poly

variables = ['p','q','t','b','h']
p,q,t,b,h = [Poly.var(tuple(variables), n) for n in variables]
D = p+q+p*q
V = 20-12*h
S = 3-p*q-D*t*t+2*b*t
gap = 2*D*(V-S)-2*(D*t-b)**2-q*(2*p-3*h+4)**2-p*(2*q-3*h+4)**2

def spec():
    return IdealSpec(
        variables=variables,
        equations=[h*h-2, b*b-p*q*(1-p)*(1-q)],
        claim=gap,
        cofactors=[-9*(p+q), -2],
        title='House: one global weighted sum-of-squares gap identity',
    )
