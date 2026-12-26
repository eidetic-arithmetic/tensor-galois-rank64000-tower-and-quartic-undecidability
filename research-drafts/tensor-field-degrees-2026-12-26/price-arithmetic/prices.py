"""Exact shared-bit inventory toolkit. Standard library only.

Hyperedges are frozensets of hashable site names. Prices are additive
in bits. A BoxFiber uses sites (color, index), colors 0..4. Its sparse
expansion uses unary coefficients to keep the equations easy to inspect.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def cut(weights, side, withdrawn=()):
    """Price after a minimum nonzero contraction of the withdrawn sites."""
    side, out = frozenset(side), frozenset(withdrawn)
    if side & out:
        raise ValueError("a withdrawn site has no side")
    return sum(w for e, w in weights.items() if e.isdisjoint(out) and e & side and e - side)


def boolean_prices(weights):
    """All nonzero nonconstant Boolean coefficients, without enumerating cuts."""
    out = Counter()
    for e, w in weights.items():
        for k in range(1, len(e)+1):
            c = (-1)**(k+1)-int(k == len(e))
            if c:
                for sub in combinations(e, k):
                    out[frozenset(sub)] += c*w
    return {s: x for s, x in out.items() if x}


def evaluate(coeffs, side):
    return sum(x for s, x in coeffs.items() if s <= side)


def margins(weights, order=4):
    sums = Counter()
    for e, w in weights.items():
        for sub in combinations(e, order):
            sums[frozenset(sub)] += w
    return {s: x for s, x in sums.items() if x}


def edge(*indices):
    return frozenset(enumerate(indices))


class BoxFiber:
    """Compiler of Theorem 4.1. Supply a feasible point to exhibit the profile.

    The compiled cell (*address[i],0,0) is the original coordinate i.
    The all-zero and mixed-sign equations and free variables are allowed.
    """
    def __init__(self, A, b, bounds):
        self.A = [tuple(row) for row in A]
        self.b = list(b)
        self.bounds = list(bounds)
        p = len(bounds)
        flat = [x for row in self.A for x in row]+self.b+self.bounds
        if not all(isinstance(v, int) for v in flat) or any(x < 0 for x in bounds):
            raise ValueError("use integral coefficients and nonnegative integral bounds")
        if len(self.A) != len(b) or any(len(row) != p for row in self.A):
            raise ValueError("inconsistent equation dimensions")
        source = list(range(p))
        incidence = [[] for _ in range(p)]
        def equation(terms):
            for j, sign in terms:
                incidence[j].append((self.eq_count, sign))
            self.eq_count += 1
        self.eq_count = 0
        for row in self.A:
            terms = []
            for i, value in enumerate(row):
                for occurrence in range(abs(value)):
                    j = i
                    if occurrence:
                        j = len(source)
                        source.append(i)
                        incidence.append([])
                        equation([(i, -1), (j, 1)])
                    terms.append((j, 1 if value > 0 else -1))
            equation(terms)
        self.address = [None]*p
        self.cells = {}
        self.sizes = [self.eq_count, self.eq_count, len(source)+1, 2, 2]

        def fresh(color):
            u = self.sizes[color]
            self.sizes[color] += 1
            return (color, u)

        for layer, entries in enumerate(incidence):
            i = source[layer]

            def put(left, right, private):
                assert left[0] != right[0]
                row, col = sorted((left, right))
                key = (row[1], col[1], layer)
                plus = left[0] == 0
                assert key not in self.cells
                self.cells[key] = (i, plus)
                if plus and self.address[i] is None:
                    self.address[i] = key
                if private:
                    slack = (row[1], col[1], len(source))
                    assert slack not in self.cells
                    self.cells[slack] = (i, not plus)

            if not entries:
                square = [fresh(a) for a in (0, 1, 0, 1)]
                for a, b1 in zip(square, square[1:]+square[:1]):
                    put(a, b1, True)
                continue
            arcs = [((0, e), (1, e)) if sign > 0 else ((1, e), (0, e))
                    for e, sign in entries]
            for (a, end), (start, _) in zip(arcs, arcs[1:]+arcs[:1]):
                put(a, end, False)
                mid = fresh(1-end[0])
                put(end, mid, True)
                if end[0] != start[0]:
                    nxt = fresh(end[0])
                    put(mid, nxt, True)
                    mid = nxt
                put(mid, start, True)
        assert all(a is not None for a in self.address)

    def encode(self, x, copies=1):
        x = list(map(Fraction, x))
        if len(x) != len(self.bounds) or copies < 0:
            raise ValueError("invalid point or dilation")
        if any(u < 0 or u > copies*M for u, M in zip(x, self.bounds)):
            raise ValueError("point outside box")
        if any(sum(a*v for a, v in zip(row, x)) != copies*y
               for row, y in zip(self.A, self.b)):
            raise ValueError("point violates the equations")
        weights = {}
        for cell, (i, plus) in self.cells.items():
            for a in (0, 1):
                for b in (0, 1):
                    w = x[i] if plus == (a == b) else copies*self.bounds[i]-x[i]
                    if w:
                        weights[edge(*cell, a, b)] = w
        return weights

    def read(self, oracle):
        """Oracle(side, withdrawn) returns a cut or contraction bill."""
        v = (3, 0)
        total = oracle({v}, ())
        return tuple(total-oracle(edge(*cell, 0, 0), {(3, 1)}) for cell in self.address)

    def decode(self, weights, copies=1):
        x = self.read(lambda side, out: cut(weights, side, out))
        if self.encode(x, copies) != {e: w for e, w in weights.items() if w}:
            raise ValueError("not an inventory in this fiber")
        return x


if __name__ == "__main__":
    P = BoxFiber([[4, 7]], [1], [1, 1])
    fractional = P.encode([Fraction(1, 4), 0])
    prices = boolean_prices(fractional)
    assert all(x.denominator == 1 for x in prices.values())
    print("sites by color", P.sizes, "nonzero cut coefficients", len(prices))
    for t in [4, 7, 17, 28]:
        solutions = [(i, j) for i in range(t+1) for j in range(t+1) if 4*i+7*j == t]
        for x in solutions:
            y = P.encode(x, t)
            assert P.decode(y, t) == x
            assert boolean_prices(y) == {s: t*c for s, c in prices.items()}
        print(t, "copies:", solutions)
