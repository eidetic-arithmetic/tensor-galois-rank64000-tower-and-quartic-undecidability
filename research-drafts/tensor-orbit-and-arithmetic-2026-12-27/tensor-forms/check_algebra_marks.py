"""Replay cases for integral tables, comparison prices, and witnesses."""

from collections import Counter
from itertools import product, combinations_with_replacement
from math import gcd, lcm
from fractions import Fraction

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from algebra_marks import Marks, identity, floor_readings, unfloor
from corner_counts import product as mixed_with_opposite, simple


def local(sizes, m):
    """Unramified extensions. Each field has all invariants of order dividing m."""
    def scale(a):
        return lambda z: (z[0] * a % m,)

    return Marks(sizes, {e: (m,) for e in sizes},
                 {(e, f): [scale(f // e)] * e for e, f in product(sizes, repeat=2)
                  if f % e == 0},
                 {(e, (a,)): m // gcd(a, m) for e in sizes for a in range(m)})


def matrix_check(sys, degrees):
    """Compare actual Smith factors with the predicted diagonal."""
    blocks, stabilizers = [], []
    for f in sys.centers:
        for d in degrees:
            for c, o in sys.orbits[f].items():
                if d % sys.indices[f, c] == 0:
                    blocks.append((f, d, c))
                    stabilizers.append(len(sys.embeddings[f, f]) // len(o))
    tables = [sys.table({a: 1}) for a in blocks]
    matrix = Matrix([[t[f][d, c] for t in tables] for f, d, c in blocks])

    def snf(m):
        return Counter(int(abs(d)) for d in smith_normal_form(m, domain=ZZ).diagonal())

    actual = snf(matrix)
    assert actual == snf(Matrix.diag(*stabilizers))
    print("integral table", len(blocks), "Smith counts", sorted(actual.items()))
    return blocks


def rejects(action):
    try:
        action()
    except ValueError as exc:
        return str(exc)
    raise AssertionError("invalid table accepted")


def rational():
    # k=Q and a quadratic field with a pair of conjugate opposite 3-torsion colors.
    base = {("k", "k"): [identity], ("k", "F"): [lambda z: (0,)],
            ("F", "F"): [identity, lambda z: (-z[0] % 3,)]}
    sys = Marks(["k", "F"], {"k": (), "F": (3,)}, base,
                {("k", ()): 1, ("F", (0,)): 1, ("F", (1,)): 3, ("F", (2,)): 3})
    matrix_check(sys, [1, 2, 3, 6])
    x = Counter({("F", 3, (1,)): 1})
    table = sys.table(x)
    assert sys.decode(table) == x and table["F"] == {(3, (1,)): 1, (3, (2,)): 1}
    bad = [{"k": {}, "F": t} for t in ({(3, (0,)): 1}, {(3, (1,)): 1},
                                         {(1, (1,)): 1}, {(3, (0,)): -2})]
    print("quadratic orbit coefficients", sorted(table["F"].values()))
    print("rejected", ", ".join(rejects(lambda: sys.decode(t)) for t in bad))
    # The pure F-center factor loses cancellation at the k mark.
    a, f, p, q = sys.failure(x)
    assert (a, f) == (1, "k") and sys.multiply(x, p) == sys.multiply(x, q)
    assert p != q and p and q
    print("empty ground mark witnesses", sorted(p.items()), sorted(q.items()))
    return sys


def quaternions():
    cols = [(0, 0), (0, 1), (1, 0), (1, 1)]
    multiplier = Counter({("k", 2, cols[0]): 2,
                          ("k", 2, cols[1]): 1, ("k", 2, cols[2]): 1})
    for fields in (["k"], ["k", "K"]):
        index = {("k", c): a for c, a in zip(cols, (1, 2, 2, 4))}
        maps = {("k", "k"): [identity]}
        if "K" in fields:
            index.update({("K", c): a for c, a in zip(cols, (1, 2, 2, 2))})
            maps.update({("k", "K"): [identity], ("K", "K"): [identity, identity]})
        sys = Marks(fields, {f: (2, 2) for f in fields}, maps, index)
        degree, field, p, q = sys.failure(multiplier)
        assert degree == 4 // len(fields) and p and q and p != q
        assert sys.multiply(multiplier, p) == sys.multiply(multiplier, q)
        print("biquaternion least degree", degree, "center", field,
              "witnesses", sorted(p), sorted(q))
        matrix_check(sys, [1, 2, 4])

def cases():
    m = 6
    sys = local((1, 2, 3, 6), m)
    blocks = matrix_check(sys, (1, 2, 3, 4, 6, 12))
    for b in blocks:
        x = Counter({b: 1})
        assert sys.decode(sys.table(x)) == x
        for c in blocks:
            y = Counter({c: 1})
            out = sys.multiply(x, y)
            e, d, (a,) = b
            f, t, (h,) = c
            expected = mixed_with_opposite([simple(e, d, Fraction(a, m))],
                                           [simple(f, t, Fraction(-h, m))])
            actual = Counter({simple(u, v, Fraction(i, m)): n
                              for (u, v, (i,)), n in out.items()})
            assert actual == expected
    print("direct unramified products", len(blocks)**2)

    # Direct count by adding opposite tests after base extension.
    # For each input use a disjoint collection of all blocks and a repeated copy.
    x = Counter(blocks + blocks[::3])
    hits = 0
    for f in sys.centers:
        table = sys.mark(x, f)
        for i in range(m):
            goal = {d: n for (d, c), n in table.items() if c == (i,)}
            readings = []
            for t in range(1, 13):
                n = 0
                for (e, d, (a,)), copies in x.items():
                    # Residue centers in the base change have degree lcm(e,f)/f.
                    if lcm(e, f) == f and ((f // e) * a - i) % m == 0:
                        n += gcd(e, f) * copies * (d // t)
                readings.append(n)
            assert floor_readings(goal, 12) == readings
            assert unfloor(readings) == goal
            hits += len(readings)
    print("comparison thresholds", hits, "all decoded")

    # For this system an elementary Fourier test on pairs is available.
    # Restrict both terms independently and evaluate all characters by exponents.
    small = [(e, d, (c,)) for e in (1, 2, 3, 6) for d in (1, 2, 3, 6)
             for c in range(m) if d * c % m == 0]
    bad = Counter()
    total = 0
    for b, c in combinations_with_replacement(small, 2):
        x = Counter([b, c])
        singular = False
        for f in sys.centers:
            for r in range(m):
                # Vanishing of a sum of at most two monomials of positive weights.
                terms = [(d, e, r * a * (f // e) % m)
                         for e, d, (a,) in [b, c] if f % e == 0]
                if not terms or (len(terms) == 2 and terms[0][:2] == terms[1][:2]
                                 and (terms[0][2] - terms[1][2]) % m == m // 2):
                    singular = True
        result = sys.failure(x)
        assert (result is not None) == singular
        if result:
            degree, _, p, q = result
            assert p and q and p != q and sys.multiply(x, p) == sys.multiply(x, q)
            bad[degree] += 1
        total += 1
    print("two-block multipliers", total, "regular", total - sum(bad.values()),
          "witness degrees", sorted(bad.items()))


if __name__ == "__main__":
    rational()
    quaternions()
    cases()
