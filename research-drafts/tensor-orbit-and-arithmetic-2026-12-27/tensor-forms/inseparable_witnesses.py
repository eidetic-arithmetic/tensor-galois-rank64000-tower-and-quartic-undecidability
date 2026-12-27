"""Exact characteristic-two substitutions with no evaluation in perfect fields.

A polynomial over F2 has a frozenset of exponent vectors in u,v,t,x,y,z.
Each quotient has t^q = u^(q/2) or v^(q/2), and a local law on x,y,z.
For q=4, t^2-u or t^2-v is NONZERO and has square zero.
"""

from collections import Counter
from itertools import product

ONE = frozenset({(0,) * 6})
ZERO = frozenset()


def variable(j):
    return frozenset({tuple(int(i == j) for i in range(6))})


U, V, T, X, Y, Z = map(variable, range(6))


class Law:
    def __init__(self, q, field, padded):
        assert q >= 2 and q & (q - 1) == 0 and field in (0, 1)
        self.q = q
        self.field = field
        self.padded = padded
        self.monomials = [a for a in product(range(q + 1), repeat=3)
                          if sum(a) <= q and a[1] < q and a[2] < q]

    def reduce(self, exponents):
        a, b, c, i, j, k = exponents
        q = self.q
        if i + j + k > q:
            return ZERO
        carry, c = divmod(c, q)
        if self.field == 0:
            a += carry * (q // 2)
        else:
            b += carry * (q // 2)
        if max(j, k) < q:
            return frozenset({(a, b, c, i, j, k)})
        left = frozenset({(a + q // 2, b, c, q, 0, 0)})
        right = frozenset({(a, b + q // 2, c, q, 0, 0)})
        if self.padded:
            return left ^ right if j == q else ZERO
        return left if j == q else right

    def mul(self, left, right):
        out = ZERO
        for m in left:
            for n in right:
                out ^= self.reduce(tuple(a + b for a, b in zip(m, n)))
        return out

    def power(self, x, n):
        out = ONE
        for _ in range(n):
            out = self.mul(out, x)
        return out

    def monomial(self, xyz):
        return self.reduce((0, 0, 0) + xyz)

    def substitute(self, polynomial, images):
        out = ZERO
        for m in polynomial:
            term = self.reduce(m[:3] + (0, 0, 0))
            for var, exponent in zip(images, m[3:]):
                term = self.mul(term, self.power(var, exponent))
            out ^= term
        return out

    def images(self):
        tx = self.mul(T, X)
        if not self.padded:  # Q to P
            return X, Y ^ Z, tx ^ (Y if self.field == 0 else Z)
        # inverse, P to Q
        y, z = Z ^ tx, Y ^ Z ^ tx
        return (X, y, z) if self.field == 0 else (X, z, y)


def sign_polynomials(blocks):
    """Two characters of a group of order two, three independent degrees."""
    result = []
    for sign in (1, -1):
        f = Counter()
        for a, b, c, label in blocks:
            assert label in (0, 1) and (not label or a % 2 == b % 2 == c % 2 == 0)
            f[a, b, c] += sign**label
        result.append({i: n for i, n in f.items() if n})
    return result
