#!/usr/bin/env python3
"""Exact algebra checks for the gem and K4 witnesses in Paper IV.

Requires SymPy. All-order graph arguments are audited separately in
GEM-CHORDAL-REVIEW.md and are not claimed as algebraic certificates.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manuscript',type=Path,required=True)
    parser.add_argument('--output',type=Path,default=Path('GEM-CHORDAL-EXACT.json'))
    args=parser.parse_args()
    checks={}
    def zero(name,expr):
        value=sp.factor(sp.together(expr))
        assert value==0,(name,value)
        checks[name]=True
    l,y,x,z,v=sp.symbols('l y x z v',real=True)
    H=2+l-l**2+2*l**3/(l+2)**2
    P=2*l**4+9*l**3+6*l**2+4*l-8
    Q=4*v**4+171*v**3-1367*v**2+3684*v-3436
    J=l**8-5*l**7-26*l**6-33*l**5+43*l**4+84*l**3-156*l**2-496*l-416
    zero('H_numerator',(l+2)**2*H-(-l**4-l**3+2*l**2+12*l+8))
    zero('H_derivative',sp.diff(H,l)+P/(l+2)**3)
    zero('P_derivative',sp.diff(P,l)-(8*l**3+27*l**2+12*l+4))
    zero('elimination_A10',(l+2)**8*Q.subs(v,H)-P**2*J)
    zero('upper_gap_A11',2*(l+2)**2*(sp.Rational(5,2)-H)-(2*l**4+2*l**3+(l-2)**2))
    zero('lower_gap_A12',4*(l+2)**2*(H-sp.Rational(9,4))-(-4*l**4-4*l**3-l**2+12*l-4))
    zero('P_zero',P.subs(l,0)+8)
    zero('P_two',P.subs(l,2)-128)
    zero('P_lower_bracket',P.subs(l,sp.Rational(13,20))+sp.Rational(2909,80000))
    zero('P_upper_bracket',P.subs(l,sp.Rational(2,3))-sp.Rational(32,81))
    zero('H_lower_witness',H.subs(l,sp.Rational(2,3))-sp.Rational(83,36))
    zero('A12_rational_margin',-4*sp.Rational(2,3)**4-4*sp.Rational(2,3)**3-sp.Rational(2,3)**2+12*sp.Rational(13,20)-4-sp.Rational(559,405))
    Wgram=sp.Matrix([[1,y],[y,1]])
    UWgram=sp.diag(x**2,z**2)
    schur=l*(l+1)*(sp.eye(2)-Wgram/l+UWgram/(l*(l+1)))
    expected=sp.Matrix([[l**2-(1-x**2),-(l+1)*y],[-(l+1)*y,l**2-(1-z**2)]])
    for i,j in itertools.product(range(2),repeat=2):
        zero(f'spectral_schur_{i}_{j}',schur[i,j]-expected[i,j])
    a,b=sp.symbols('a b',real=True)
    e1,e2=sp.Matrix([1,0,0]),sp.Matrix([0,1,0])
    u2,u3=sp.Matrix([a,0,b]),sp.Matrix([0,a,b])
    T=u2*u2.T+u3*u3.T-e1*e1.T-e2*e2.T
    ideal=sp.groebner([a*a+y-1,b*b-y,l*l-y*(l+2)],a,b,l,y)
    def reduced_zero(name,expr):
        remainder=ideal.reduce(sp.expand(expr))[1]
        assert remainder==0,(name,remainder)
        checks[name]=True
    reduced_zero('attaining_u2_unit',u2.dot(u2)-1)
    reduced_zero('attaining_u3_unit',u3.dot(u3)-1)
    reduced_zero('attaining_middle_correlation',u2.dot(u3)-y)
    zero('attaining_nonedge_13',e1.dot(u3))
    zero('attaining_nonedge_14',e1.dot(e2))
    zero('attaining_nonedge_24',u2.dot(e2))
    apex=sp.Matrix([a*b,a*b,l+y])
    for i,expr in enumerate(T*apex-l*apex):
        reduced_zero(f'apex_eigenvector_coordinate_{i}',expr)
    zero('attaining_objective',(2-2*y-y*y+l).subs(y,l*l/(l+2))-H)
    zero('second_eigenvalue_negative_formula',l*l/(l+2)-l+2*l/(l+2))
    zero('attaining_y_upper_bound',1-l*l/(l+2)-(2-l)*(l+1)/(l+2))
    angles=[0,sp.pi/8,sp.pi/4,3*sp.pi/8]
    k4value=sum(sp.cos(angles[i]-angles[j])**2 for i,j in [(0,1),(1,2),(2,3)])-sp.cos(angles[0]-angles[3])**2
    zero('K4_planar_witness',sp.trigsimp(k4value)-(1+sp.sqrt(2)))
    assert sp.Poly(P,l).count_roots(0,sp.oo)==1
    checks['P_positive_root_sturm_count']=True
    assert sp.Poly(P,l).count_roots(sp.Rational(13,20),sp.Rational(2,3))==1
    checks['P_bracket_sturm_count']=True
    assert sp.Poly(Q,v).count_roots(sp.Rational(9,4),sp.Rational(5,2))==1
    checks['Q_value_bracket_sturm_count']=True
    text=args.manuscript.read_text()
    excerpts={}
    for label,start,end in [('Theorem3.5','### 3.5.','### 3.6.'),('AppendixA','## Appendix A.','## Appendix B.')]:
        section=text[text.index(start):text.index(end,text.index(start)+1)]
        excerpts[label]=hashlib.sha256(section.encode()).hexdigest()
    result={'status':'PASS','scope':'Exact algebra checks; not a Lean build or an all-order graph proof','manuscript_sha256':hashlib.sha256(args.manuscript.read_bytes()).hexdigest(),'section_sha256':excerpts,'checks':checks,'check_count':len(checks),'sympy_version':sp.__version__}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'check_count':result['check_count'],'section_sha256':excerpts},indent=2))

if __name__=='__main__':main()
