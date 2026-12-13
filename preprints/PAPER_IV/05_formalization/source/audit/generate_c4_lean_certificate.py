"""Generate proof obligations for kernel-checked C4 power enclosures.

Python proposes rational bounds only. Every inequality connecting them to
real powers is subsequently proved by Lean; generated files contain no axioms.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent
GRID = 10**35
NLOG = 70
NEXP = 40


def down(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def up(x):
    return -down(-x)


def lean(x):
    x = Q(x)
    return f"({x.numerator} / {x.denominator} : ℝ)"


def log_interval(q):
    z = (1 - q) / (1 + q)
    series = 2 * sum((z ** (2 * i + 1) / (2 * i + 1) for i in range(NLOG)), Q(0))
    # This looser geometric remainder is available directly in Mathlib.
    upper = series + 2 * z ** (2 * NLOG + 1) / (1 - z * z)
    return down(series), up(upper)


def exp_interval(y):
    series = sum((y**i / factorial(i) for i in range(NEXP)), Q(0))
    assert y / (NEXP + 1) <= Q(1, 2)
    return down(series), up(series + 2 * y**NEXP / factorial(NEXP))


def main():
    tw = Q("0.24289184930011182")
    tm = Q("0.24289184930011180707")
    tp = Q("0.24289184930011180709")
    rm = Q("2.457914286470267") / 2
    rp = Q("2.457914286470268") / 2
    qs = [tw, 1 - tw, tm, 1 - tm, tp, 1 - tp]
    logs = [log_interval(q) for q in qs]
    header = """import RationalPowerBounds

/-! Rational proposals checked by the Lean kernel against real log/exp bounds. -/
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace UnifiedPSD.C4LogCertificate
open RationalPowerBounds
noncomputable section

"""
    pieces = [header]
    for i, (q, (lo, hi)) in enumerate(zip(qs, logs)):
        pieces.append(f"def q{i} : ℝ := {lean(q)}\n")
        pieces.append(f"def logLo{i} : ℝ := {lean(lo)}\n")
        pieces.append(f"def logHi{i} : ℝ := {lean(hi)}\n")
        pieces.append(f"""
theorem log_interval_{i} : logLo{i} ≤ -Real.log q{i} ∧ -Real.log q{i} ≤ logHi{i} := by
  have h := neg_log_bounds q{i} (by norm_num [q{i}]) (by norm_num [q{i}]) {NLOG}
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo{i}, q{i}, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi{i}, q{i}, logSeriesUpper, logSeries, Finset.sum_range_succ]
""")
    pieces.append("\nend\nend UnifiedPSD.C4LogCertificate\n")
    (ROOT / "lean/C4LogCertificate.lean").write_text("".join(pieces))

    powers = [("lower_small", 0, rm), ("lower_large", 1, rm),
              ("left_derivative_small", 2, rp - 1), ("left_small", 2, rp),
              ("left_derivative_large", 3, rp - 1),
              ("right_derivative_small", 4, rp - 1), ("right_small", 4, rp),
              ("right_derivative_large", 5, rp - 1), ("upper_large", 3, rp)]
    pieces = ["""import C4LogCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace UnifiedPSD.C4PowerCertificate
open RationalPowerBounds C4LogCertificate
noncomputable section

"""]
    records = {}
    for name, qi, gamma in powers:
        ll, lu = logs[qi]
        el, _ = exp_interval(gamma * ll)
        _, eu = exp_interval(gamma * lu)
        lo, hi = down(1 / eu), up(1 / el)
        records[name] = dict(q=str(qs[qi]), gamma=str(gamma), lower=str(lo), upper=str(hi))
        pieces.append(f"def {name}_lo : ℝ := {lean(lo)}\n")
        pieces.append(f"def {name}_hi : ℝ := {lean(hi)}\n")
        pieces.append(f"""
theorem {name}_bounds : {name}_lo ≤ q{qi} ^ {lean(gamma)} ∧
    q{qi} ^ {lean(gamma)} ≤ {name}_hi := by
  have h := power_bounds_of_log_interval q{qi} {lean(gamma)} logLo{qi} logHi{qi}
    {lean(el)} {lean(eu)} {NEXP}
    (by norm_num [q{qi}]) (by norm_num) (by norm_num [logLo{qi}])
    log_interval_{qi}.1 log_interval_{qi}.2
    (by norm_num [logLo{qi}, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi{qi}, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi{qi}])
  constructor
  · exact le_trans (by norm_num [{name}_lo]) h.1
  · exact le_trans h.2 (by norm_num [{name}_hi])
""")
    pieces.append("\nend\nend UnifiedPSD.C4PowerCertificate\n")
    (ROOT / "lean/C4PowerCertificate.lean").write_text("".join(pieces))
    (ROOT / "audit/c4-power-proposed-bounds.json").write_text(json.dumps({
        "status": "rational proposals; see Lean build and axiom receipts for certification",
        "log_terms": NLOG, "exp_terms": NEXP, "grid": str(GRID), "powers": records
    }, indent=2) + "\n")
    print(f"Generated {len(qs)} log intervals and {len(powers)} real-power intervals")


if __name__ == "__main__":
    main()
