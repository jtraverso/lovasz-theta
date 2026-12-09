"""Total loss at most 5/43 forces a strict two-prism angular margin."""
from certo import Spec
from z3 import And, Reals


def spec():
    u, v, r = Reals("sqrt_middle_loss sqrt_last_loss root_two")
    p = Spec()
    p.assume("loss_norms", And(u >= 0, v >= 0))
    p.assume("budget", 43*(u*u+v*v) <= 5)
    p.assume("positive_square_root", And(r > 0, r*r == 2))
    angular_score = u*u + ((1+r)*u+r*v)**2
    p.claim(And(2*(u+v)**2 < 1, 8127*angular_score <= 8126))
    return p
