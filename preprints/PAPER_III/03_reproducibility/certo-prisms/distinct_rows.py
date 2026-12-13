"""Two column maxima cannot occupy their unique common off-diagonal row."""
from certo import Spec
from z3 import And, Reals


def spec():
    total, first, second, product = Reals("total first second product")
    p = Spec()
    p.assume("total_residual", And(0 <= first, 0 <= second, first + second <= total, 2*total < 1))
    p.assume("residual_product", And(product >= 0, product*product <= first*second))
    p.claim(2*product < 1-total)
    return p
