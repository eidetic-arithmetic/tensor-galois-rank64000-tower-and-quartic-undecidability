"""Exact finite checks for the two-anchor construction in manuscript III.

This script checks ordered tensor spans over Q. It does not decide an
infinite family or verify the Diophantine and elliptic-curve inputs.
"""
from fractions import Fraction
from itertools import permutations, product
from math import comb


def add(target, source, scale=1):
    for key, value in source.items():
        target[key] = target.get(key, 0) + scale * value
        if not target[key]:
            del target[key]
    return target


def tensor(left, right):
    return {s + t: x * y for s, x in left.items() for t, y in right.items()}


def word(*letters):
    return {letters: 1}


def wedge(a, b):
    return {(a, b): 1, (b, a): -1}


class Span:
    """Sparse row elimination over the rationals, indexed by ordered words."""

    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        v = v.copy()
        while v:
            key = min(v)
            if key not in self.rows:
                break
            add(v, self.rows[key], -v[key])
        return v

    def insert(self, v):
        v = self.reduce(v)
        if v:
            key = min(v)
            self.rows[key] = {k: Fraction(x, v[key]) for k, x in v.items()}

    def contains(self, v):
        return not self.reduce(v)


def four_slots(pairs):
    # The pairs include all products of marked vectors. Test the full
    # span of their paired products, including permutations across pairs.
    span = Span()
    orders = list(permutations(range(4)))
    for i, left in enumerate(pairs):
        for right in pairs[i:]:
            value = tensor(left, right)
            images = set()
            for order in orders:
                image = {tuple(w[j] for j in order): x for w, x in value.items()}
                key = tuple(sorted(image.items()))
                if key not in images:
                    images.add(key)
                    span.insert(image)
    return span


def check_traceless():
    terms = [word(i, j) for i, j in permutations(range(3), 2)]
    terms += [{(0, 0): 1, (i, i): -1} for i in (1, 2)]
    span = four_slots(terms)
    assert len(span.rows) == 3**4
    assert all(span.contains(word(*v)) for v in product(range(3), repeat=4))
    print("Ordered fourth powers from traceless pairs: all 81 basis words.")


def check_anchor():
    # e,f are anchors. The quadratic unknowns a,b,c represent x²,xy,y².
    e, f, x, y, a, b, c = range(7)
    anchors, linear, extra = [e, f], [x, y], [a, b, c]
    pairs = [word(i, j) for i, j in product(anchors, repeat=2)]
    pairs += [wedge(i, j) for i in anchors for j in linear + extra]
    pairs += [{(i, j): 1, (e, [a, b, c][i + j - 2*x]): -1}
              for i, j in product(linear, repeat=2)]
    pairs += [word(i, j) for i in linear + extra for j in extra]
    # On the collapsed family W(t) is (x+t y) times the linear forms.
    pairs += [{(e, a): 1, (f, b): 1}, {(e, b): 1, (f, c): 1}]
    span = four_slots(pairs)
    count = hits = 0
    for A, B, C, D in product(range(-3, 4), repeat=4):
        v = {}
        for i, j, scale in [(e, x, A), (f, x, B), (e, y, C), (f, y, D)]:
            if scale:
                v[i, j] = v[j, i] = scale
        # (A+tB)x+(C+tD)y must be proportional to x+t y over Q(t).
        expected = B == C == 0 and D == A
        acquired = span.contains(tensor(v, v))
        assert acquired == expected, (A, B, C, D)
        hits += acquired
        count += 1
    assert hits == 7
    print(f"Full tensor squares: {count} tests, {hits} available including zero.")
    print(f"Dimension in four ordered slots: {len(span.rows)} of {7**4}.")


def multiply(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            k = tuple(x + y for x, y in zip(i, j))
            add(out, {k: a*b})
    return out


def check_higher():
    for d in range(2, 17):
        c2, c3 = Fraction(-3), Fraction(7)
        a, b = comb(d, 2)/c2, comb(d, 2)/c3
        # Functional values on symmetrized monomials are divided powers.
        assert a*c2/comb(d, 2) == b*c3/comb(d, 2) == 1
        dy = {(d, 0, 0): 1, (d-2, 2, 0): -a}
        dz = {(d, 0, 0): 1, (d-2, 0, 2): -b}
        ly, lz, j = {(d-1, 1, 0): 1}, {(d-1, 0, 1): 1}, {(d-2, 1, 1): 1}
        p = multiply(dy, dz)
        add(p, multiply(ly, ly), a)
        add(p, multiply(lz, lz), b)
        add(p, multiply(j, j), -a*b)
        assert p == {(2*d, 0, 0): 1}
        q = add(multiply(ly, dz), multiply(lz, j), b)
        assert q == {(2*d-1, 1, 0): 1}
        assert add(multiply(p, dy), multiply(ly, q), a) == {(3*d, 0, 0): 1}
    print("Coefficient normalizations and power identities for d = 2 through 16.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks execute.")
    check_traceless()
    check_anchor()
    check_higher()
