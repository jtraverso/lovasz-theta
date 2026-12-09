"""Exact arithmetic checks for Paper III. Run with Python 3 and SymPy 1.14.

The output is a deterministic JSON record on stdout. The finite enumerations
exercise the constructions; the manuscript proves their general statements.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from math import prod
from random import Random

import sympy as sp


def oracle(a, b, c):
    """Return the support value, the three correlations and the selected case."""
    candidates = [(abs(a - b) - c, Q(-1), "endpoint"),
                  (abs(a + b) + c, Q(1), "endpoint")]
    if a * b * c < 0:
        t = ((a * b / c)**2 - a*a - b*b) / (2*a*b)
        if -1 < t < 1:
            h = -a*b/(2*c) - c*(a*a+b*b)/(2*a*b)
            candidates.append((h, t, "interior"))
    h, t, branch = max(candidates, key=lambda row: row[0])
    s = h - c*t
    if s == 0:
        return h, (Q(1), t, t), "zero_norm"
    return h, ((a+b*t)/s, (b+a*t)/s, t), branch


def psd_three(diagonal, off):
    """All seven principal minors of a real symmetric 3-by-3 matrix."""
    x, y, z = diagonal
    a, b, c = off
    minors = (x, y, z, x*y-a*a, x*z-b*b, y*z-c*c,
              x*y*z+2*a*b*c-x*c*c-y*b*b-z*a*a)
    return all(m >= 0 for m in minors)


def check_triangle_case(weights):
    a, b, c = weights
    h, correlations, branch = oracle(a, b, c)
    u, v, t = correlations
    assert a*u + b*v + c*t == h
    assert psd_three((1, 1, 1), correlations)
    # Dual certificate: choose D so that the diagonal of (D-W)R vanishes.
    # The PSD test below is independent of the scalar candidate formula.
    # W has off-diagonal entries equal to half of each edge weight.
    d = ((a*u+b*v)/2, (a*u+c*t)/2, (b*v+c*t)/2)
    assert psd_three(d, (-a/2, -b/2, -c/2))
    assert sum(d) == h
    return branch


def triangle_checks():
    grid = [Q(n) for n in range(-15, 16)]
    cases = Counter(check_triangle_case(weights) for weights in product(grid, repeat=3))
    rng = Random(24989840)
    for _ in range(1000):
        check_triangle_case(tuple(Q(rng.randrange(-30, 31), rng.randrange(1, 20))
                                  for _ in range(3)))
    h, entries, _ = oracle(Q(1), Q(1), Q(-1))
    assert h == Q(3, 2) and (1+h)/2 == Q(5, 4)
    assert tuple((1+t)/2 for t in entries) == (Q(3, 4), Q(3, 4), Q(1, 4))
    return {"integer_triples": sum(cases.values()), "grid": "[-15,15]^3",
            "rational_triples": 1000, "integer_branch_counts": dict(cases),
            "test": "rational primal and dual PSD certificates with equal objectives"}


def geometry_checks():
    x, y, w = sp.symbols("x y w")
    a, b, c = 2*x-1, 2*y-1, 2*w-1
    triangle = sp.Matrix([[1,a,b],[a,1,c],[b,c,1]])
    assert sp.expand(triangle.det()-4*(4*x*y*w-(x+y+w-1)**2)) == 0

    # Put z=s^p. Differentiate f(z)=(1-z)^r twice along z(s), with z'=pz/s.
    z, s, p, r = sp.symbols("z s p r", positive=True)
    f = (1-z)**r
    z1, z2 = p*z/s, p*(p-1)*z/s**2
    factor = r*p*z*(1-z)**(r-2)/s**2
    second = sp.diff(f, z, 2)*z1**2 + sp.diff(f, z)*z2
    # Positive factor above; p*r=2 then leaves the sign of z+1-p.
    normalized = sp.powsimp(second / factor, force=True)
    assert sp.simplify(normalized - (z*(p*r-1) - (p-1))) == 0
    assert sp.expand((z*(p*r-1)-(p-1)).subs(r, 2/p) - (z+1-p)) == 0
    # p>=2 yields a negative sign in 0<z<1. For 1<=p<2 take z=p/2.
    assert sp.simplify((z+1-p).subs(z, p/2) - (2-p)/2) == 0

    # In the a,b plane choose a=(1,0), b=(t,s), with s^2+t^2=1.
    t, s, lam = sp.symbols("t s L", real=True)
    a, b = sp.Matrix([1, 0]), sp.Matrix([t, s])
    determinant = (lam*sp.eye(2) - a*a.T + b*b.T).det()
    circle = s*s+t*t-1
    assert sp.rem(determinant-(lam**2-s*s), circle, t) == 0
    assert sp.rem(1+t*t+s-(sp.Rational(9,4)-(s-sp.Rational(1,2))**2),
                  circle, t) == 0
    root3 = sp.sqrt(3)
    a, b = sp.Matrix([root3/2, sp.Rational(1,2)]), sp.Matrix([sp.Rational(1,2), root3/2])
    assert a.dot(a) == b.dot(b) == 1
    assert a[0]**2 + b[1]**2 + a.dot(b)**2 == sp.Rational(9, 4)
    # The disjoint assignment to edges ac and bd attains the benchmark two.
    assert {0, 2}.isdisjoint({1, 3})
    return {"triangle_determinant":"identity (2.5), zero polynomial residual",
            "path": "normalized F'' sign = z+1-p at z=s^p, pr=2",
            "diamond": "sharp upper bound 9/4, attained; disjoint-clique value 2"}


def local_states(block, weights):
    """All matchings, and the affine-elliptope state for a triangle."""
    states = [(frozenset(), Q(0))]
    for m in range(1, len(block)+1):
        for selected in combinations(block, m):
            ends = frozenset(v for edge in selected for v in edge)
            if len(ends) == 2*m:
                states.append((ends, sum(weights[e] for e in selected)))
    ends = frozenset(v for edge in block for v in edge)
    if len(block) == len(ends) == 3:
        w = tuple(weights[e] for e in block)
        states.append((ends, (sum(w)+oracle(*w)[0])/2))
    return states


def block_checks():
    # A four-cycle and three triangles with a vertex incident to three blocks;
    # the final edge is a bridge. Vertex 0 is the root for the recursion.
    blocks = [[(0,1),(0,2),(1,2)], [(0,3),(3,4),(4,5),(0,5)],
              [(4,6),(4,7),(6,7)], [(0,8),(0,9),(8,9)], [(7,10)]]
    nodes = [set(v for e in block for v in e) for block in blocks]
    rng = Random(4701)
    for i in range(128):
        weights = {e: Q(rng.randrange(-7,8), rng.randrange(1,10))
                   for block in blocks for e in block}
        if i < 2:  # The tie and all-negative cases exercise empty subproblems.
            weights = {e: Q(-i) for e in weights}
        states = [local_states(block, weights) for block in blocks]

        def pack(idx, used):
            if idx == len(blocks):
                return Q(0)
            return max(w+pack(idx+1, used|occ) for occ,w in states[idx]
                       if occ.isdisjoint(used))

        @cache
        def vertex(v, parent):
            values = []
            for j, vs in enumerate(nodes):
                if v not in vs or j == parent:
                    continue
                by_occupancy = ([], [])
                for occ, w in states[j]:
                    subtree = w+sum(vertex(u,j)[int(u in occ)] for u in vs-{v})
                    by_occupancy[int(v in occ)].append(subtree)
                values.append(tuple(map(max, by_occupancy)))
            base = sum((costs[0] for costs in values), Q(0))
            gain = max([Q(0)]+[take-skip for skip,take in values])
            return base+gain, base

        assert vertex(0, -1)[0] == pack(0, frozenset())
    return {"weight_assignments":128, "blocks":["K3","C4","K3","K3","K2"],
            "test":"exact block recursion against exhaustive compatible-state enumeration"}


def perfect_matchings(neighbors, remaining):
    if not remaining:
        yield frozenset()
        return
    u = min(remaining, key=lambda i: (len(neighbors[i] & remaining), i))
    for v in sorted(neighbors[u] & remaining):
        edge = (min(u, v), max(u, v))
        for rest in perfect_matchings(neighbors, remaining - {u, v}):
            yield rest | {edge}


def verify_orientation(n, directions):
    vertices = list(range(n))
    edges = list(combinations(vertices, 2))
    neighbors = {i: set() for i in range(3 * n)}
    external = {}
    external_inverse = {}

    def add(i, j):
        neighbors[i].add(j)
        neighbors[j].add(i)

    for v in vertices:
        add(3 * v, 3 * v + 1)
        add(3 * v + 1, 3 * v + 2)
    for e, reverse in zip(edges, directions):
        u, v = reversed(e) if reverse else e
        key = tuple(sorted((3 * u + 2, 3 * v)))
        add(*key)
        external[key] = e
        external_inverse[e] = key

    assert all(not (neighbors[i] & neighbors[j]) for i in neighbors for j in neighbors[i])
    projected = set()
    for lifted in perfect_matchings(neighbors, set(neighbors)):
        projection = frozenset(external[e] for e in lifted if e in external)
        assert len(projection) == n // 2
        assert {v for edge in projection for v in edge} == set(vertices)
        assert projection not in projected
        projected.add(projection)

        reconstruction = {external_inverse[e] for e in projection}
        ports = {v for edge in reconstruction for v in edge}
        for v in vertices:
            unused, = {3 * v, 3 * v + 2} - ports
            reconstruction.add(tuple(sorted((3 * v + 1, unused))))
        assert reconstruction == set(lifted)

    expected = set(perfect_matchings({v: set(vertices) - {v} for v in vertices}, set(vertices)))
    assert projected == expected
    assert len(projected) == prod(range(1, n, 2))
    return len(projected)


def matching_checks():
    rng = Random(7303)
    rows = []
    for n in (2, 4, 6, 8, 10):
        edges = list(combinations(range(n), 2))
        if n <= 4:
            directions = list(product((False, True), repeat=len(edges)))
        else:
            directions = [[False]*len(edges), [(u+v)%3 == 0 for u,v in edges]]
            directions += [[bool(rng.getrandbits(1)) for _ in edges] for _ in range(8)]
        total = 0
        for orient in directions:
            total = verify_orientation(n, orient)
        rows.append({"n": n, "N": 3*n, "orientations": len(directions),
                     "perfect_matchings_each":total})
    return {"test":"no triangles; exhaustive projection and inverse on all perfect matchings",
            "rows":rows}


def clique_six_checks():
    # Fixed vertex order used in Proposition 2.4. Work exactly over Q(sqrt(2)).
    e = [sp.eye(3)[:, i] for i in range(3)]
    u = e+[(e[i]+e[j])/sp.sqrt(2) for i,j in combinations(range(3),2)]
    basis = sp.Matrix.hstack(*u)
    gram = basis.T*basis
    assert gram.rank() == 3
    coords = [(i,j) for i in range(3) for j in range(i,3)]
    independent = sp.Matrix([[v[i]*v[j] for i,j in coords] for v in u])
    assert independent.rank() == 6
    shifted = (sp.ones(6)+gram)/2
    weights = []
    for first, second in ((0,5),(1,4),(2,3)):
        col = sp.zeros(6,1)
        col[first], col[second] = 1, sp.sqrt(2)
        weights.append(col)
    nullvectors = sp.Matrix.hstack(weights[0]-weights[1],weights[0]-weights[2])
    assert nullvectors.rank() == 2 and shifted.rank() == 4
    assert sp.simplify(shifted*nullvectors) == sp.zeros(6,2)
    return {"rank_R":3,"outer_product_span_dimension":6,"rank_shifted":4,
            "verified_independent_kernel_relations":2}


def prism_checks():
    # Enumerate both cyclic supports and all signs of their ordered columns.
    axes = (1, 2, 3)
    matrices = [tuple(a*s for a,s in zip(perm,sign))
                for perm in permutations(axes) if all(i!=p for i,p in zip(axes,perm))
                for sign in product((-1,1), repeat=3)]
    assert len(matrices) == 16
    two_hop = {abs(first[abs(second[0])-1]) for first,second in product(matrices, repeat=2)}
    assert two_hop == set(axes)
    local_loss = Q(5,43)
    max_second_residual = 2*local_loss
    assert max_second_residual < Q(1,2)

    # Young's inequality is exactly a square. The rational upper bound
    # 99/70 for sqrt(2) is strict since 99² - 2*70² = 1.
    a, b = sp.symbols("a b", nonnegative=True)
    young = Q(14,27)
    assert sp.expand(young*a**2 + b**2/young - 2*a*b - (14*a-27*b)**2/378) == 0
    root_two_upper = Q(99,70)
    assert root_two_upper**2 - 2 == Q(1,4900)
    first_coefficient = 4 + 2*root_two_upper + young*(2+root_two_upper)
    second_coefficient = 2 + (2+root_two_upper)/young
    angular_factor = max(first_coefficient, second_coefficient)
    assert angular_factor == Q(8126,945)
    score_upper = angular_factor*local_loss
    score_slack = 1-score_upper
    assert score_upper == Q(8126,8127) and score_slack == Q(1,8127)

    source_gap = Q(172,2925)
    source_limit = Q(1,17)
    assert 0 < source_gap < source_limit and source_limit-source_gap == Q(1,49725)
    # For a good-bad edge the good color is fixed. For a bad-bad edge
    # the two colors are independent. Both events have probability 1/3.
    colors = range(3)
    good_bad = Q(sum(0 == y for y in colors), 3)
    bad_bad = Q(sum(x == y for x,y in product(colors, repeat=2)), 9)
    assert good_bad == bad_bad == Q(1,3)
    gap_coefficient = local_loss/(12*good_bad)
    relative_gap = source_gap*gap_coefficient
    open_endpoint = source_limit*gap_coefficient
    assert gap_coefficient == Q(5,172)
    assert relative_gap == Q(1,585) and open_endpoint == Q(5,2924)
    assert Q(1,600) < relative_gap < open_endpoint
    return {"signed_zero_diagonal_permutations":len(matrices),
            "two_hop_pairs":len(matrices)**2, "reachable_palette_lines":sorted(two_hop),
            "second_prism_total_residual_upper":str(max_second_residual),
            "young_parameter":str(young), "sqrt_two_rational_upper":str(root_two_upper),
            "angular_score_factor_upper":str(angular_factor),
            "angular_score_upper":str(score_upper), "angular_score_slack_at_least":str(score_slack),
            "local_loss_cutoff":str(local_loss), "source_gap":str(source_gap),
            "open_endpoint_for_source_deficiency":str(source_limit),
            "expected_monochromatic_probability_on_edges_meeting_bad":str(good_bad),
            "relative_gap_per_unit_source_deficiency":str(gap_coefficient),
            "open_endpoint_for_relative_gap":str(open_endpoint), "relative_gap":str(relative_gap)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are part of this validation.")
    result = {"triangle":triangle_checks(), "symbolic_identities":geometry_checks(),
              "block_recursion":block_checks(), "perfect_matching_face":matching_checks(),
              "K6_witness":clique_six_checks(), "prism_gap":prism_checks(),
              "sympy_version":sp.__version__, "status":"PASS"}
    print(json.dumps(result, indent=2, sort_keys=True))
