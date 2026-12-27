"""Checks of the two subset pencils and the locally cyclic quartic."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod

I = range(4)
words = list(permutations(I))


def det(matrix):
    a = [row[:] for row in matrix]
    last = sign = 1
    for col in range(len(a)-1):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            sign *= -1
        x = a[col][col]
        for i in range(col+1, len(a)):
            for j in range(col+1, len(a)):
                z = a[i][j]*x-a[i][col]*a[col][j]
                assert z % last == 0
                a[i][j] = z//last
        last = x
    return sign*a[-1][-1]


def quartic():
    f = [1, -1, -7, 2, 9]
    derivative = [(4-i)*f[i] for i in I]
    sylvester = [[0]*i+f+[0]*(2-i) for i in range(3)]
    sylvester.extend([0]*i+derivative+[0]*(3-i) for i in I)
    assert det(sylvester) == 163**2
    for p, factors in [(2, [[1, 1], [1, 0, 1, 1]]),
                       (5, [[1, -2, -1], [1, 1, 1]]),
                       (163, [[1, -56]]+[[1, -36]]*3)]:
        data = [1]
        for factor in factors:
            if len(factor) >= 3:
                for x in range(p):
                    assert sum(a*x**i for i, a in enumerate(reversed(factor))) % p
            new = [0]*(len(data)+len(factor)-1)
            for i, a in enumerate(data):
                for j, b in enumerate(factor):
                    new[i+j] += a*b
            data = new
        assert all((a-b) % p == 0 for a, b in zip(data, f, strict=True))
    print("Quartic discriminant 163^2, degrees 1+3 at 2, 2+2 at 5, simple and triple roots at 163.")


def arrows(b):
    labels = [s for s in range(15) if b == 15 or s.bit_count() != 2 or s in (3, 12)]
    assert len(labels) == b
    q = (2, -3, 5, 7)
    edges = {(s, i): (s | (1 << i)) % 15 for s in labels for i in I
             if not (s >> i) & 1 and (s | (1 << i)) % 15 in labels}
    def weight(s, t):
        return t if not s else q[s.bit_length()-1] if s.bit_count() == 1 else 1

    counts = Counter()
    for word, start in product(words, labels):
        s, coeff = start, 1
        for i in word:
            if (s, i) not in edges:
                break
            coeff *= weight(s, 11)
            s = edges[s, i]
        else:
            assert s == start
            counts[start] += 1
            if start == 0:
                assert coeff == 11*q[word[0]]
    assert counts[0] == (8 if b == 11 else 24)
    assert max(counts[s] for s in labels if s) <= 6

    for x in product((-1, 1, 2), repeat=5):
        t = 11
        matrix = [[x[0]*int(i == j) for j in labels] for i in labels]
        for (s, i), end in edges.items():
            matrix[labels.index(end)][labels.index(s)] = x[i+1]*weight(s, t)
        c = (2 if b == 11 else 6)*sum(q)
        assert det(matrix) == x[0]**(b-4)*(x[0]**4-t*c*prod(x[1:]))

    tests = 0
    for h in product((-2, 1, 3), repeat=4):
        t = prod(h)
        D = {s: Fraction(prod(h[i] for i in I if s >> i & 1), t) if s else 1 for s in labels}
        for (s, i), end in edges.items():
            assert D[end]*weight(s, t) == h[i]*weight(s, 1)*D[s]
            tests += 1
    print(f"{b} labels, {len(edges)} arrows, {counts[0]} return orders at empty, "
          f"243 determinants and {tests} arrow identities.")


if __name__ == "__main__":
    quartic()
    arrows(11)
    arrows(15)
