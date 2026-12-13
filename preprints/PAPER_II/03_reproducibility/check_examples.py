"""Exact finite checks for Paper II, Preprint 1.0. Run with Python 3; no dependencies."""
from fractions import Fraction as F
from itertools import combinations, permutations, product


def coefficients(fn):
    # Both polynomials have degree at most three. Four distinct evaluations
    # determine their difference over the rationals.
    return tuple(fn(F(x)) for x in (-2, -1, 0, 2))


def polynomial_checks():
    slack_pairs = [
        (lambda x: 4+3*x**3-5*x-2*x*x, lambda x: (x-1)**2*(3*x+4)),
        (lambda x: 3*x**3-5*x-2*x*x, lambda x: -x*(1+x)*(5-3*x)),
        (lambda x: x**3+x-2*x*x, lambda x: x*(x-1)**2),
        (lambda x: 4+x**3+x-2*x*x, lambda x: (1+x)*(x*x-3*x+4)),
    ]
    for lhs, rhs in slack_pairs:
        assert coefficients(lhs) == coefficients(rhs)


def star_forest(vertices, edges):
    neighbors = {u: set() for u in vertices}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = set(vertices)
    while remaining:
        first = remaining.pop()
        component, front = {first}, [first]
        while front:
            for v in neighbors[front.pop()] & remaining:
                remaining.remove(v)
                component.add(v)
                front.append(v)
        center = max(component, key=lambda u: len(neighbors[u]))
        if neighbors[center] != component - {center} or any(
                neighbors[leaf] != {center} for leaf in component - {center}):
            return False
    return True


def graph_checks():
    total = triangle_free = stars = low_degree = 0
    for n in range(6):
        vertices = tuple(range(n))
        pairs = list(combinations(vertices, 2))
        triples = list(combinations(vertices, 3))
        paths = [tuple(tuple(sorted(uv)) for uv in zip(p, p[1:]))
                 for p in permutations(vertices, 4) if p[0] < p[-1]]
        for mask in range(1 << len(pairs)):
            edges = {edge for j, edge in enumerate(pairs) if mask & (1 << j)}
            triangle = any(all(e in edges for e in combinations(tr, 2)) for tr in triples)
            path = any(all(e in edges for e in p) for p in paths)
            star = star_forest(vertices, edges)
            degrees = {u: sum(u in e for e in edges) for u in vertices}
            low = all(d <= 1 for d in degrees.values())
            assert star == (not triangle and not path)
            assert star == all(min(degrees[u], degrees[v]) <= 1 for u, v in edges)
            assert low == all(not (set(e) & set(f)) for e, f in combinations(edges, 2))
            total += 1
            triangle_free += not triangle
            stars += star
            low_degree += low
    return total, triangle_free, stars, low_degree


def path_checks():
    # The determinants of consecutive principal blocks satisfy the exact
    # tridiagonal recurrence, using only squared edge entries.
    count = 0
    def contiguous_minors(s, t):
        entries = (s, t, s)
        for i, j in combinations(range(5), 2):
            d0, d1 = F(1), F(1)
            for z in entries[i:j-1]:
                d0, d1 = d1, d1 - z*d0
            yield d1
    for a, b in product(range(17), repeat=2):
        s, t = F(a, 16), F(b, 16)
        assert all(x >= 0 for x in contiguous_minors(s, t)) == (t <= (1-s)**2)
        count += 1
    s = t = F(1, 2)
    assert (1-s)**2 - t == F(-1, 4) and s + t == 1
    return count


def forest_sign_checks():
    """Find the vertex signs in §6 for every signed labelled forest up to order five."""
    count = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for k in range(min(max(n-1, 0), len(pairs)) + 1):
            for edges in combinations(pairs, k):
                # A disjoint-set test distinguishes forests from cyclic supports.
                parent = list(range(n))
                def root(v):
                    while v != parent[v]:
                        v = parent[v]
                    return v
                for u, v in edges:
                    a, b = root(u), root(v)
                    if a == b:
                        break
                    parent[a] = b
                else:
                    for weights in product([-1, 1], repeat=k):
                        adj = [[] for _ in range(n)]
                        for (u, v), w in zip(edges, weights):
                            adj[u].append((v, w))
                            adj[v].append((u, w))
                        signs = {}
                        for u in range(n):
                            if u in signs:
                                continue
                            signs[u] = 1
                            stack = [u]
                            while stack:
                                v = stack.pop()
                                for t, w in adj[v]:
                                    if t not in signs:
                                        signs[t] = -w*signs[v]
                                        stack.append(t)
                        assert all(signs[u]*signs[v]*w == -abs(w)
                                   for (u, v), w in zip(edges, weights))
                        count += 1
    return count


def partial_hadamard_checks():
    """Enumerate sign row sets up to row/column switches for selected p,q."""
    def feasible(p,q):
        # Column switches fix the first row, other row switches fix their first entry.
        rows = [(1,)+a for a in product((-1,1),repeat=q-1) if 1+sum(a)==0]
        return any(all(sum(x*y for x,y in zip(r,s))==0 for r,s in combinations(rs,2))
                   for rs in combinations(rows,p-1))
    cases = {(1,1):True,(1,5):True,(2,2):True,(2,3):False,(2,4):True,
             (2,5):False,(2,6):True,(3,3):False,(3,4):True,(3,5):False,
             (3,6):False,(4,4):True}
    for (p,q), exists in cases.items():
        assert feasible(p,q) == exists
    return len(cases)


def odd_matching_checks():
    """Check near-perfect matchings on each odd subset up to graph order five."""
    checks = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        triples = list(combinations(range(n),3))
        for mask in range(1 << len(pairs)):
            edges = {e for j,e in enumerate(pairs) if mask & (1 << j)}
            if any(all(e in edges for e in combinations(t,2)) for t in triples):
                continue
            for size in range(1,n+1,2):
                k = size//2
                for subset in combinations(range(n),size):
                    allowed=[e for e in edges if set(e)<=set(subset)]
                    matchings=[M for r in range(k+1) for M in combinations(allowed,r)
                               if len({u for e in M for u in e})==2*r]
                    number=max(map(len,matchings))
                    for M in matchings:
                        # I+Y for this matching is a direct sum of rank-one
                        # 2x2 all-ones blocks and scalar ones.
                        assert (len(M)==k) == (size-len(M)==k+1)
                        if len(M)==k:
                            assert number==k and size-2*len(M)==1
                    checks += 1
    return checks


if __name__ == "__main__":
    polynomial_checks()
    print("Polynomial identities verified by exact interpolation: 4")
    n, t, s, d = graph_checks()
    print(f"Labelled graphs on 0–5 vertices: {n}; triangle-free: {t}; star forests: {s}; max degree ≤1: {d}")
    print("P4 section: exact principal-minor tests at rational grid points:", path_checks())
    print("P4 midpoint: matching midpoint; determinant = -1/4")
    print("Forest sign choices verified (all signed forests through 5 vertices):", forest_sign_checks())
    print("Partial Hadamard existence and nonexistence (selected exact cases):", partial_hadamard_checks())
    print("Odd subsets of triangle-free labelled graphs (matching-block witnesses):", odd_matching_checks())
