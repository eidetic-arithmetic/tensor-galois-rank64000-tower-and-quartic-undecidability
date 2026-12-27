"""Independent raw binary flag tests and exact symbolic mixed products."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product as cartesian
from math import gcd, isqrt

from corner_counts import (BinaryAlgebra, bits, flag_count, leading, observations,
                           product, settings, simple)


def tensor(a, b):
    n = len(b)

    def outer(x, y):
        return sum(y << (n * i) for i in bits(x))

    return [[outer(a[i][j], b[r][s])
             for j, s in cartesian(range(len(a)), range(n))]
            for i, r in cartesian(range(len(a)), range(n))]


def matrix(n, cuts=()):
    pairs = [(i, j) for i in range(n) for j in range(n)
             if all(i < t or j >= t for t in cuts)]
    return [[1 << pairs.index((i, l)) if j == k else 0 for k, l in pairs]
            for i, j in pairs]


def local(n):
    return [[1 << (i + j) if i + j < n else 0 for i in range(n)] for j in range(n)]


def direct(a, b):
    n = len(a)
    return [r + [0] * len(b) for r in a] + [[0] * n + [x << n for x in r] for r in b]


def raw():
    f4 = [[1, 2], [2, 3]]
    f8 = [[1, 2, 4], [2, 4, 3], [4, 3, 6]]
    mat = matrix(2)
    tri = matrix(2, (1,))
    examples = [
        ("F4", f4, [(1, 2)]),
        ("F4 x F2", direct(f4, local(1)), [(1, 2), (1, 1)]),
        ("M2", mat, [(2, 1)]),
        ("UT3", matrix(3, (1, 2)), [(1, 1)] * 3),
        ("block_21", matrix(3, (2,)), [(2, 1), (1, 1)]),
        ("dual_M2", tensor(mat, local(2)), [(2, 1)]),
        ("F4_F4", tensor(f4, f4), [(1, 2)] * 2),
        ("F4_F8", tensor(f4, f8), [(1, 6)]),
        ("M2_F4", tensor(mat, f4), [(2, 2)]),
        ("UT2_F4", tensor(tri, f4), [(1, 2)] * 2),
        ("UT2_UT2", tensor(tri, tri), [(1, 1)] * 4),
        ("M2_UT2", tensor(mat, tri), [(2, 1)] * 2),
        ("M4", tensor(mat, mat), [(4, 1)]),
    ]
    total = [0, 0, 0]
    for name, table, expected in examples:
        algebra = BinaryAlgebra(table)
        mul = algebra.multiply
        assert all(mul(mul(i, j), k) == mul(i, mul(j, k))
                   for i, j, k in cartesian(algebra.units, repeat=3))
        n, counts = algebra.raw_flags()
        for (v, t), c in counts.items():
            assert c == sum(flag_count(m, s, v, t) for m, s in expected), (name, v, t)
        row = [n, algebra.tested, len(counts)]
        total = [x + y for x, y in zip(total, row)]
        print(name, "idempotents, slices, settings", *row)
    print("binary totals", *total)



def inventory(bound):
    blocks = [simple(e, d, Fraction(n, d))
              for e in range(1, bound + 1)
              for d in range(1, isqrt(bound // e) + 1)
              for n in range(d)]

    def rec(free, offset):
        yield ()
        for i in range(offset, len(blocks)):
            e, d, _ = blocks[i]
            w = e * d * d
            if w <= free:
                for rest in rec(free - w, i):
                    yield (blocks[i],) + rest

    return list(rec(bound, 0))[1:]


def compare(bound):
    inputs = inventory(bound)
    order = list(settings(bound))
    blocks = set(a for r in inputs for a in r)

    def packed(terms):
        # Each radix digit occupies enough bits for its value even in a sum
        # of four products. Reading the top nonzero digit uses integers.
        values = [observations(terms, *setting) for setting in order]
        flags, prices = zip(*values)
        return tuple(sum(x << (width * i) for i, x in enumerate(reversed(a)))
                     for a in (flags, prices))

    width = (4 * bound**2 + 1).bit_length()
    pairs = {(a, b): packed(product([a], [b])) for a in blocks for b in blocks}
    assert all(pairs[a, b] == pairs[b, a] for a, b in pairs)

    def score(x, y):
        u, v = 0, 0
        for a, m in x.items():
            for b, n in y.items():
                p, q = pairs[a, b]
                u += p * m * n
                v += q * m * n
        return u, v

    bags = list(map(Counter, inputs))
    self_score = [score(x, x) for x in bags]
    total, separated, unequal_tails = 0, 0, 0
    for i, j in combinations_with_replacement(range(len(inputs)), 2):
        pred = leading(inputs[i], inputs[j])
        xy = score(bags[i], bags[j])
        results = tuple(u + v - 2 * w
                        for u, v, w in zip(self_score[i], self_score[j], xy))
        if pred is None:
            assert i == j and results == (0, 0)
        else:
            (e, t), value = pred
            s = width * (len(order) - 1 - order.index((e, t)))
            for q in results:
                assert q > 0 and abs(q - (value << s)) * 2 < 1 << s
            unequal_tails += results[0] != results[1]
            separated += 1
        total += 1
    print("unramified local dimension <=", bound, "simple classes", len(blocks),
          "lists", len(inputs), "settings", len(order))
    print("pairs", total, "different", separated,
          "different tails with same first discrepancy", unequal_tails)


def cases():
    a, b = (simple(1, 3, Fraction(i, 3)) for i in (1, 2))
    for x, y, v, t in [([a], [b], 1, 9),
                        ([simple(1, 2)], [simple(1, 2, Fraction(1, 2))], 1, 4)]:
        signature = [observations(product(l, r), v, t)
                     for l, r in [(x, x), (y, y), (x, y)]]
        assert signature == [(1, 1), (1, 1), (0, 0)]
        print("division test", (v, t), signature)
    x = Counter({simple(1, 256): 1, simple(1, 1): 131072})
    y = Counter({simple(1, 16): 768})
    signature = []
    for l, r in [(x, x), (y, y), (x, y)]:
        mixed = Counter()
        for i in l:
            for j in r:
                for block, count in product([i], [j]).items():
                    mixed[block] += count * l[i] * r[j]
        signature.append(observations(mixed, 1, 256**2))
    assert signature == [(1, 1), (0, 0), (0, 0)]
    print("equal whole rate", (1, 256**2), signature)

    for bound in (100, 1000, 10000, 1000000):
        lower = len(range(isqrt(bound) + 1, bound))
        lower_semi = len(range(bound // 2 + 1, bound - isqrt(bound)))
        upper = sum(bound // (d * d) for d in range(1, isqrt(bound) + 1))
        print("dimension", bound, "settings upper, lower, semisimple lower",
              upper, lower, lower_semi)


if __name__ == "__main__":
    raw()
    compare(12)
    cases()
