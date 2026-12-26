"""Exact regression tests. Run from this directory with Python 3."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from random import Random
from prices import BoxFiber, boolean_prices, margins, cut, evaluate, edge


def test_small():
    left, right = range(5), range(5, 8)
    w = {frozenset(u+v): F(1, 2) for u in combinations(left, 2)
         for v in combinations(right, 2)}
    w.update({frozenset(u): F(1, 4) for u in combinations(left, 2)})
    table = boolean_prices(w)
    for mask in range(256):
        S = {i for i in range(8) if mask >> i & 1}
        assert cut(w, S) == evaluate(table, S)
        assert cut(w, S).denominator == 1
    assert not any(all(frozenset(q) in w for q in combinations(five, 4))
                   for five in combinations(range(8), 5))
    # Independent parity filling test on all 1024 subsets of K5 triangles.
    triangles = list(combinations(left, 3))
    loads = []
    for mask in range(1 << len(triangles)):
        c = Counter(pair for i, T in enumerate(triangles) if mask >> i & 1
                    for pair in combinations(T, 2))
        if all(c[e] % 2 for e in combinations(left, 2)):
            loads.append(max(c.values()))
    assert min(loads) == 3
    print("Eight-site example: 256 cuts, 1024 triangle subsets, minimum odd load", min(loads))


def test_binary_lift():
    # All binary three-way 2x2x2 tables. Compute cut prices independently
    # from all 10-site cuts for the two different Latin arrays.
    groups = {}
    for t in product([0, 1], repeat=8):
        w = {edge(i,j,k,a,b): 1 for i,j,k,a,b in product(range(2), repeat=5)
             if t[4*i+2*j+k] == (a == b)}
        key = tuple(sorted((tuple(sorted(s)), z) for s, z in margins(w).items()))
        groups.setdefault(key, []).append(w)
    assert len(groups) == 255
    pair, = [g for g in groups.values() if len(g) == 2]
    a, b = pair
    sites = tuple(product(range(5), range(2)))
    assert boolean_prices(a) == boolean_prices(b)
    for mask in range(1 << len(sites)):
        S = {v for j, v in enumerate(sites) if mask >> j & 1}
        assert cut(a, S) == cut(b, S)
    for e in a:
        if (3, 0) in e:
            assert cut(a, e, {(3,1)})+1 == cut(b, e, {(3,1)})
    print("Binary lift: 256 arrays, 255 margin classes; all 1024 cuts equal in the doubleton")


def test_boxes():
    rng = Random(7631)
    total = 0
    for _ in range(36):
        p, n = rng.randint(1, 3), rng.randint(0, 2)
        A = [[rng.randint(-2, 2) for _ in range(p)] for _ in range(n)]
        M = [rng.randint(1, 2) for _ in range(p)]
        witness = [rng.randint(0, m) for m in M]
        b = [sum(a*v for a, v in zip(row, witness)) for row in A]
        model = BoxFiber(A, b, M)
        w = model.encode(witness)
        base = boolean_prices(w)
        for t in [0, 1, 2]:
            for x in product(*(range(m*t+1) for m in M)):
                if not all(sum(a*v for a, v in zip(row, x)) == t*rhs
                           for row, rhs in zip(A, b)):
                    continue
                y = model.encode(x, t)
                assert model.decode(y, t) == x
                assert boolean_prices(y) == {k: t*c for k, c in base.items() if t}
                z = model.encode([u+v for u, v in zip(x, witness)], t+1)
                assert Counter(y)+Counter(w) == z
                total += 1
    print("Signed box systems: 36; solutions checked for addition, decoding, cut identity:", total)


def test_dilations():
    checks = 0
    for a, b in [(2, 3), (3, 5), (4, 7), (4, 6)]:
        P = BoxFiber([[a, b]], [1], [1, 1])
        base = boolean_prices(P.encode([F(1, a), 0]))
        assert all(v.denominator == 1 for v in base.values())
        assert base == boolean_prices(P.encode([0, F(1, b)]))
        for t in range(0, a*b+1):
            for i in range(t//a+1):
                if (t-a*i) % b:
                    continue
                x = i, (t-a*i)//b
                y = P.encode(x, t)
                assert P.decode(y, t) == x
                assert boolean_prices(y) == {s: t*v for s, v in base.items() if t}
                checks += 1
    print("Two-generator profiles: 4; graded solutions checked:", checks)


if __name__ == "__main__":
    test_small()
    test_binary_lift()
    test_boxes()
    test_dilations()
