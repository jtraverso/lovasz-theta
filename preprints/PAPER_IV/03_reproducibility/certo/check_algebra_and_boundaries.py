#!/usr/bin/env python3
"""Supplementary exact SymPy checks. These are not Certo or Lean claims."""
import json
from pathlib import Path
import sympy as s

ROOT=Path(__file__).resolve().parent
checks={}
def check(name,expression):
    checks[name]=s.expand(expression)==0
    assert checks[name],(name,s.expand(expression))

a,b,c,d,e=s.symbols('a b c d e',real=True)
x=1-b-c;u=x-a*(1-c);v=x-d*(1-b)
F=x-a*(1-2*c)-d*(1-2*b)+2*a*d
check('C5_four_edge_identity',x*F-u*v-a*c*v-b*d*u-a*d*(1-3*b*c))
check('C5_margin_identity',1-3*b*c-s.Rational(1,4)-s.Rational(3,4)*(b-c)**2-s.Rational(3,4)*(1-b-c)*(1+b+c))
check('C5_boundary_b_one',F.subs({b:1,c:0,a:0})-d)
check('C5_boundary_c_one',F.subs({c:1,b:0,d:0})-a)
check('C5_boundary_b_c_interior',F.subs({a:0,d:0})-(1-b-c))
z=[a,b,c,d,e];m=sum(z)
F5=1-m+2*sum(z[i]*z[(i+2)%5] for i in range(5))
rhs=(m-1)**2+sum(t*t for t in z)+sum((z[i]+z[(i+1)%5])*(s.Rational(1,2)-z[i]-z[(i+1)%5]) for i in range(5))
check('C5_full_support_identity',F5-rhs)
check('C5_large_adjacent_pair_step',F5-F-e*(2*(b+c)-1))

p,q,t,B,h=s.symbols('p q t B h',real=True)
D=p+q+p*q;V=20-12*h;S=3-p*q-D*t*t+2*B*t
gap=2*D*(V-S)-2*(D*t-B)**2-q*(2*p-3*h+4)**2-p*(2*q-3*h+4)**2
check('house_certificate_cofactors',gap+9*(p+q)*(h*h-2)+2*(B*B-p*q*(1-p)*(1-q)))
check('house_boundary_D_zero',S.subs({p:0,q:0,B:0})-3)
rr=s.sqrt(2);y=(3*rr-4)/2;tt=rr-1
check('house_attainment_stationarity',(2+y)*tt-(1-y))
check('house_attainment_value',S.subs({p:y,q:y,t:tt,B:y*(1-y)})-(20-12*rr))

U,W=s.symbols('U W',real=True);A=a+U;BB=b+W
T=A+BB-2*A*BB+2*a*b
check('K2m_corner_decomposition',1-T-(1-A)*(1-BB)-(U-a)*b-A*W)

receipt={'status':'PASS','engine':'SymPy '+s.__version__,
    'scope':'Supplementary exact identities and boundary substitutions; distinct from the real Certo receipt and Lean build.',
    'checks':checks}
(ROOT/'ALGEBRA-BOUNDARY-CHECKS.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks)}))
