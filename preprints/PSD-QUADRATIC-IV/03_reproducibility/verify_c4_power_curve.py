"""Exact rational certificate for the C4 full-retention threshold.

Python standard library only. No floating-point arithmetic is used in the
certificate. This is an arithmetic verification, not a Lean formalization.
The analytic reduction and global-maximum argument are in the manuscript (Theorem 4.7 and Appendix B).
"""

from fractions import Fraction as Q
from pathlib import Path
import json


OUT = Path(__file__).resolve().parent
GRID = 10**60


def down(v):
    return Q((v.numerator * GRID) // v.denominator, GRID)


def up(v):
    return -down(-v)


def neg_log_interval(x, terms=110):
    """Enclose -log(x), 0<x<=1, by an atanh series with exact tail."""
    assert 0 < x <= 1
    z = (1 - x) / (1 + x)
    z2 = z * z
    term = z
    total = Q(0)
    for j in range(terms):
        total += term / (2 * j + 1)
        term *= z2
    lower = 2 * total
    # The remaining terms have denominators >=2*terms+1.
    tail = 2 * term / ((2 * terms + 1) * (1 - z2))
    return down(lower), up(lower + tail)


def exp_interval(y, terms=90):
    """Enclose exp(y), y>=0, by positive Taylor sums and a geometric tail."""
    assert y >= 0 and y < terms + 2
    term = Q(1)
    total = term
    for j in range(1, terms + 1):
        term *= y / j
        total += term
    first_omitted = term * y / (terms + 1)
    tail = first_omitted / (1 - y / (terms + 2))
    return down(total), up(total + tail)


def power_interval(x, exponent):
    """Enclose x**exponent for rational 0<x<=1 and exponent>=0."""
    assert 0 < x <= 1 and exponent >= 0
    if exponent == 0 or x == 1:
        return Q(1), Q(1)
    nl, nu = neg_log_interval(x)
    el, _ = exp_interval(down(exponent * nl))
    _, eu = exp_interval(up(exponent * nu))
    return down(1 / eu), up(1 / el)


def obstruction_lower(p, x):
    al, _ = power_interval(1 - x, p)
    bl, bu = power_interval(x, p)
    assert 0 <= bl <= bu <= Q(1, 2)
    # b -> 2*b-2*b*b is increasing on [0,1/2].
    return down(al + 2 * bl - 2 * bl * bl - 1)


def maximum_box_upper(p, xl, xu):
    _, au = power_interval(1 - xl, p)
    _, bu = power_interval(xu, p)
    assert 0 <= bu <= Q(1, 2)
    return up(au + 2 * bu - 2 * bu * bu - 1)


def derivative_interval(p, x):
    # F'_p(x)/p = 2*x**(p-1)*(1-2*x**p)-(1-x)**(p-1).
    al, au = power_interval(x, p - 1)
    bl, bu = power_interval(x, p)
    cl, cu = power_interval(1 - x, p - 1)
    assert 0 < bl <= bu < Q(1, 2)
    return (
        down(2 * al * (1 - 2 * bu) - cu),
        up(2 * au * (1 - 2 * bl) - cl),
    )


def decimal_bound(v, places=48, upper=False):
    scale = 10**places
    numerator = -((-v.numerator * scale) // v.denominator) if upper else (
        (v.numerator * scale) // v.denominator
    )
    sign = "-" if numerator < 0 else ""
    digits = str(abs(numerator)).zfill(places + 1)
    return sign + digits[:-places] + "." + digits[-places:]


def interval_record(bounds):
    lower, upper = bounds
    return {"lower": decimal_bound(lower), "upper": decimal_bound(upper, upper=True)}


def main():
    r_lower = Q("2.457914286470267")
    r_upper = Q("2.457914286470268")
    p_lower, p_upper = r_lower / 2, r_upper / 2
    x_witness = Q("0.24289184930011182")
    x_lower = Q("0.24289184930011180707")
    x_upper = Q("0.24289184930011180709")
    assert 1 < p_lower < p_upper < 2
    assert 0 < x_lower < x_upper < Q(1, 2)

    lower_gap = obstruction_lower(p_lower, x_witness)
    derivative_left = derivative_interval(p_upper, x_lower)
    derivative_right = derivative_interval(p_upper, x_upper)
    upper_gap = maximum_box_upper(p_upper, x_lower, x_upper)
    assert lower_gap > 0
    assert derivative_left[0] > 0
    assert derivative_right[1] < 0
    assert upper_gap < 0

    # Exact r=2 value: A(b)+b = 7/8+2*(b-1/4)**2.
    b = Q(1, 4)
    A = 1 - 2 * b + 2 * b * b
    assert A + b == Q(7, 8)
    assert A / (A + b) == Q(5, 7)
    assert b / (A + b) == Q(2, 7)

    result = {
        "status": "Exact rational series bounds plus the analytic argument in the manuscript (Theorem 4.7 and Appendix B); not Lean certified",
        "r_threshold_strict_lower": "2.457914286470267",
        "r_threshold_strict_upper": "2.457914286470268",
        "lower_witness_x": str(x_witness),
        "lower_F_minus_one_certified_lower": decimal_bound(lower_gap),
        "upper_exponent_local_maximum_x_box": [str(x_lower), str(x_upper)],
        "upper_exponent_F_derivative_over_p_at_x_lower": interval_record(derivative_left),
        "upper_exponent_F_derivative_over_p_at_x_upper": interval_record(derivative_right),
        "upper_F_minus_one_on_box_certified_upper": decimal_bound(upper_gap, upper=True),
        "power_enclosures": {
            "arithmetic": "fractions.Fraction; all interval rounding is outward",
            "log_series_terms": 110,
            "exp_series_terms": 90,
            "rounding_denominator": str(GRID),
        },
        "kappa_at_r_two": "7/8",
    }
    output_path = OUT / "c4_power_curve_certificate.json"
    output_path.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS: lower exponent has an exact positive obstruction gap.")
    print("PASS: upper exponent has its unique interior local maximum in the certified box.")
    print("PASS: the whole certified box has F_p(x)<1.")
    print("PASS: 2.457914286470267 < r_0 < 2.457914286470268.")
    print("PASS: kappa_2(C4)=7/8.")
    print(f"Wrote {output_path.name}.")


if __name__ == "__main__":
    main()

