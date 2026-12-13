"""Source deficiency 172/2925 and local cutoff 5/43 yield relative loss 1/585."""
from certo import Spec
from z3 import Reals


def spec():
    m, e, d, loss, target = Reals("edges bad_incident bad_degree loss target")
    p = Spec()
    p.assume("bad_incident_edges", 516*m <= 2925*e)
    p.assume("degree_count", e <= d)
    p.assume("loss_per_bad_copy", 5*d <= 43*loss)
    p.assume("target", target == 12*m)
    p.claim(target <= 585*loss)
    return p
