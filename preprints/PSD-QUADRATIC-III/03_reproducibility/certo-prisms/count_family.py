"""The 5/43 cutoff transports each fixed source deficiency delta to 5*delta/172."""
from certo import Spec
from z3 import Reals


def spec():
    m, e, d, loss, target, delta = Reals("edges bad_incident bad_degree loss target delta")
    p = Spec()
    p.assume("bad_incident_edges", 3*delta*m <= e)
    p.assume("degree_count", e <= d)
    p.assume("loss_per_bad_copy", 5*d <= 43*loss)
    p.assume("target", target == 12*m)
    p.claim(5*delta*target <= 172*loss)
    return p
