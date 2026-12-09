"""A column's small entry is accounted for by the other column's residual."""
from certo import Spec
from z3 import And, Reals


def spec():
    total, first, other, small, large, neighbor = Reals("total first other small large neighbor")
    p = Spec()
    p.assume("squared_entries", And(large >= 0, small >= 0, neighbor >= 0))
    p.assume("total_residual", And(0 <= first, 0 <= other, first + other <= total, 2*total < 1))
    p.assume("column_norm", large + small == 1-first)
    p.assume("neighbor_maximum", 2*neighbor >= 1-other)
    p.assume("single_overlap", small*neighbor <= first*other)
    p.claim(large >= 1-total)
    return p
