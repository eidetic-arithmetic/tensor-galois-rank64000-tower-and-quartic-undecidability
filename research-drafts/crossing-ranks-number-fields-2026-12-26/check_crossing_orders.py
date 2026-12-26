"""Exact finite checks for Tensor Galois III, section 13.

The tensor identities are polynomial and can be tested on small split
matrices. Existence in a division algebra uses the proof in the manuscript.
"""

from itertools import product
from math import prod
from random import Random


def independent(rows):
    """Fraction-free elimination on an integer square matrix."""
    rows = [row[:] for row in rows]
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return False
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for i in range(j + 1, len(rows)):
            a, b = rows[j][j], rows[i][j]
            rows[i] = [a*x - b*y for x, y in zip(rows[i], rows[j])]
    return True


def check_lists(b, c, targets):
    lengths = (2, b, c)
    n = prod(lengths)
    assert prod(targets) == n
    assert sum(n // d for d in lengths) <= n - 3
    for p, target in targets.items():
        m = n // p
        first, = (d for d in lengths if d % p == 0)
        second = c if first == b else b
        assert p <= second and m >= 30
        maxima = []
        for d in lengths:
            blocks = []
            if d == first:
                q, r = divmod(n // d, p)
                assert r
                blocks = [[q + (i < r) for i in range(p)] for _ in range(d // p)]
            elif d == second:
                q = m // d
                blocks = [[q + 1, q - 1] + [q]*(p - 2)] + [[q]]*(d - p)
            else:
                blocks = [[m // d]]*d
            rows = [[] for _ in range(p)]
            for cycle in blocks:
                if len(cycle) == p:
                    assert independent([cycle[i:] + cycle[:i] for i in range(p)])
                for i in range(p):
                    j = i % len(cycle)
                    rows[i].extend(cycle[j:] + cycle[:j])
            assert all(len(row) == d and min(row) > 0 and sum(row) == m for row in rows)
            assert all(sum(column) == n // d for column in zip(*rows))
            maxima.append(max(rows[0]))
        assert m - sum(maxima) == target >= 3
        print(f"p={p:2d}  block={m:4d}  moving={first:2d},{second:2d}  slack={target:3d}")


def transpose(a):
    return list(zip(*a))


def mm(a, b):
    columns = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def total(matrices):
    return [[sum(column) for column in zip(*rows)] for rows in zip(*matrices)]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def opposite(a, b, c):
    # The ordinary matrix algebra representing A^op tensor B tensor C^op.
    return kron(transpose(a), kron(b, transpose(c)))


def bar(a):
    return [[a[1][1], -a[0][1]], [-a[1][0], a[0][0]]]


def check_products(rng, b, c):
    def matrix(n):
        return [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]

    def element():
        return [(matrix(2), matrix(b), matrix(c)) for _ in range(2)]

    u, v, w = element(), element(), element()
    va = total(opposite(*parts) for parts in v)
    wa = total(opposite(*parts) for parts in w)
    ia, ib, ic = map(identity, (2, b, c))
    jmat = [[0, 1], [-1, 0]]
    # Directly calculate sum u_B v u_C w u_A in the opposite algebra.
    y = total(mm(mm(mm(mm(opposite(ia, q, ic), va), opposite(ia, ib, r)), wa),
                 opposite(a, ib, ic)) for a, q, r in u)
    # Independently form T as a sum of operators in D tensor G.
    ops = [(a, bar(x), mm(q, s), mm(r, t)) for a, q, r in u for x, s, t in v]
    bw = [(mm(a, jmat), q, r) for a, q, r in w]
    indices = list(product(range(2), range(2), range(b), range(c)))
    inner = list(product(range(b), range(c)))
    cut14 = [[sum(a[i][k]*x[l][j]*q[e][f]*r[h][d] for a, x, q, r in ops)
              for j, k, f, h in indices] for i, l, e, d in indices]
    right = [[sum(a[k][j]*q[f][g]*r[o][h] for a, q, r in bw)
              for g, o in inner] for j, k, f, h in indices]
    assert mm(cut14, right) == [
        [sum(y[(a*b+e)*c+d][(i*b+g)*c+o]*jmat[a][l] for a in range(2))
         for g, o in inner] for i, l, e, d in indices]
    # Undo the crossing. The resulting matrix factors through b*c columns.
    ix = {index: i for i, index in enumerate(indices)}
    cut13 = [[cut14[ix[i, l, e, d]][ix[j, k, f, h]] for j, l, f, d in indices]
             for i, k, e, h in indices]
    col = [[sum(a[i][k]*q[e][g]*r[h][o] for a, q, r in u)
            for g, o in inner] for i, k, e, h in indices]
    row = [[sum(bar(a)[l][j]*q[g][f]*r[o][d] for a, q, r in v)
            for j, l, f, d in indices] for g, o in inner]
    assert mm(col, row) == cut13


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_lists(7, 15, {2: 29, 3: 19, 5: 11, 7: 7})
    check_lists(21, 55, {2: 500, 3: 333, 5: 199, 7: 142, 11: 90})
    rng = Random(2310)
    for b, c in product((2, 3), repeat=2):
        for _ in range(48):
            check_products(rng, b, c)
    print("192 split triples passed both flattening identities")
