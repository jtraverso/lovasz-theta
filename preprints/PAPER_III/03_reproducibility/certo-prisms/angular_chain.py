"""Positive unit components satisfying the linear angle-comparison test exceed a majority."""
from certo import Spec
from z3 import And, Reals


def spec():
    a, b, x, y, r = Reals("cos_first sin_first cos_second sin_second root_two")
    p = Spec()
    p.assume("unit_components", And(a >= 0, b >= 0, x >= 0, y >= 0,
                                    a*a+b*b == 1, x*x+y*y == 1))
    p.assume("positive_square_root", And(r > 0, r*r == 2))
    p.assume("angle_test", a > b+r*y)
    p.claim(r*(a*x-b*y) > 1)
    return p
