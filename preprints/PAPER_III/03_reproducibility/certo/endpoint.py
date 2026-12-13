"""For q >= 0, maximizing the normalized triangle score at u only needs the lower secant bound."""
from certo import Spec
from z3 import Reals

def spec():
    q,l,s,u = Reals("q l s u")
    p = Spec()
    p.assume("nonnegative_curvature", q >= 0)
    p.assume("lower_endpoint", l <= s)
    p.assume("upper_endpoint", s <= u)
    p.assume("endpoint_secant", 1 + q*(l+u) >= 0)
    p.claim(s + q*s*s <= u + q*u*u)
    return p
