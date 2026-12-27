"""Independent exact finite tests. No third-party dependencies."""
from itertools import combinations, product


def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs, k)


def centralizer(d, S, q, overlap=False):
    """Build all linear equations H T = T H and H v = v, H in B.

    Homogenize at H=I, testing all upper triangular perturbations incl.
    singular ones. Full row-span membership modulo p is cross-checked
    over Q below using Fraction for smaller instances.
    """
    n = d+1
    slots = [(i, j) for j in range(d) for i in range(j+1)] + [(d, d)]
    rows = list(S[:q])
    cols = list(S[q-int(overlap):2*q-int(overlap)])
    if overlap:
        cols = cols[1:]+cols[:1]
    T = [[0]*n for _ in range(n)]
    # U J R, one superdiagonal Jordan block
    for a, i in enumerate(cols):
        for t in [a, a+1]:
            if t >= q:
                continue
            for h in (i, d):
                for j in {cols[t], rows[t]}:
                    T[h][j] += 1
    equations = []
    for a, b in product(range(n), repeat=2):
        equations.append([int(a == i)*T[j][b]-int(b == j)*T[a][i]
                          for i, j in slots])
    for h in S[2*q-int(overlap):]:
        for a in range(n):
            equations.append([int(a == i and j in (d, h)) for i, j in slots])
    targets = [[int(i == j == a)-int(i == j == d) for i, j in slots] for a in S]
    return equations, targets


def sieve(equations, targets, p):
    from fractions import Fraction
    basis = {}
    def reduce_row(v):
        v = {i: x for i, x in enumerate(v) if x}
        while v:
            i = min(v)
            if i not in basis:
                break
            a = v[i]
            for j, b in basis[i].items():
                x = v.get(j, 0)-a*b
                if p:
                    x %= p
                if x:
                    v[j] = x
                else:
                    v.pop(j, None)
        return v
    for row in equations:
        v = reduce_row(row)
        if v:
            i = min(v)
            inv = pow(v[i], -1, p) if p else Fraction(1, v[i])
            basis[i] = {j: (x*inv) % p if p else x*inv for j, x in v.items()}
    for row in targets:
        assert not reduce_row(row)


def test_pins():
    totals = [0, 0]
    for d in range(2, 10):
        for S in subsets(range(d)):
            if not S:
                continue
            for q in range(len(S)//2+1+int(len(S) == d and d % 2)):
                eqs, goals = centralizer(d, S, q, 2*q > d)
                sieve(eqs, goals, 101)
                totals[1] += 1
                if d <= 7:
                    sieve(eqs, goals, 0)
                    totals[0] += 1
    print("Jordan centralizer systems over Q and F101:", *totals)


def test_codes():
    total = pairs = 0
    for p, max_d in [(2, 6), (3, 4), (5, 3)]:
        for d in range(2, max_d+1):
            for r in range(1, min(d, 3)+1):
                words = list(product(range(p), repeat=r))
                eye = [tuple(int(i == j) for i in range(r)) for j in range(r)]
                def dot(a, b):
                    return sum(x*y for x, y in zip(a, b)) % p
                for tail in product(words, repeat=d-r):
                    cols = eye + list(tail)
                    weights = {u: sum(dot(u, c) != 0 for c in cols) for u in words[1:]}
                    first = dict.fromkeys(words[1:], d+1)
                    for S in subsets(range(d)):
                        # Dynamic image enumeration, independent of row weights.
                        image = {words[0]}
                        for i, c in enumerate(cols):
                            if i not in S:
                                image = {tuple((x+a*y) % p for x, y in zip(v, c))
                                         for v in image for a in range(p)}
                        for delta in first.keys()-image:
                            first[delta] = min(first[delta], len(S))
                    for delta, price in first.items():
                        assert price == min(w for u, w in weights.items() if dot(u, delta))
                        pairs += 1
                    total += 1
    print("Systematic matrices and nonzero differences:", total, pairs)


def test_shapes():
    count = 0
    for d, m, L in product(range(2, 41), range(2, 13), range(1, 12)):
        if d == 2 and L < 3:
            continue
        M = m*L*d*(d+1)//2
        shapes = [(M-i*m,)+(m,)*i for i in range(d+1)]
        shapes += [(M-2*m*(d-1),)+(2*m,)*(d-1),
                   tuple(m*L*i for i in range(d, 0, -1))]
        assert len(shapes) == len(set(shapes))
        assert all(sum(s) == M and tuple(sorted(s, reverse=True)) == s for s in shapes)
        if d >= 3:
            h = d//2
            assert sum(abs(m*(i-h)) for i in range(d+1)) == m*((d+1)**2//4)
            assert 2*m*(d-1) > m*d
        count += 1
    print("Marker and extremal shape checks:", count)


if __name__ == "__main__":
    test_pins()
    test_shapes()
    test_codes()
