"""Flag and symmetric-price observations. No floating-point comparisons.

The raw binary routine takes only multiplication entries. The separate
model uses unramified centers over a local field, with Brauer invariants
modulo one and ordinary degrees. Invariant zero covers finite fields too.
"""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt, lcm


def settings(bound):
    for v in range(1, bound + 1):
        for d in range(isqrt(bound // v), 0, -1):
            yield v, d * d


def flag_count(n, s, v, t):
    """One simple component Mat_n(D) of ground division dimension s."""
    return n // ((t * v + s - 1) // s) if s <= v else 0


def price_count(n, e, h, v, t):
    """Center degree e, division degree h, cost threshold v."""
    return n // t if e**4 * h**9 <= v**4 else 0


def simple(e, d, a=0):
    a = Fraction(a) % 1
    if e < 1 or d < 1 or d % a.denominator:
        raise ValueError("inadmissible degree or invariant")
    return e, d, a


def mixed(left, right):
    """Multiplicity, simple class of a tensor product with the opposite."""
    e, d, a = left
    f, r, b = right
    u = lcm(e, f)
    return gcd(e, f), simple(u, d * r, (u // e) * a - (u // f) * b)


def product(x, y):
    terms = Counter()
    for i in x:
        for j in y:
            mult, block = mixed(i, j)
            terms[block] += mult
    return terms


def observations(terms, v, t):
    flags = prices = 0
    for (e, d, a), multiplicity in terms.items():
        h = a.denominator
        flags += multiplicity * flag_count(d // h, e * h * h, v, t)
        prices += multiplicity * price_count(d // h, e, h, v, t)
    return flags, prices


def leading(x, y):
    support = Counter(x)
    support.subtract(y)
    if not any(support.values()):
        return None
    e, neg_d = min((b[0], -b[1]) for b in support if support[b])
    norm = sum(e * c * c for (f, d, _), c in support.items()
               if (f, -d) == (e, neg_d))
    return (e, neg_d**2), norm


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return list(pivots.values())


def clique_size(adj, mask):
    """Exact maximum clique inside a bit mask."""
    best = 0

    def visit(n, left):
        nonlocal best
        best = max(best, n)
        while n + left.bit_count() > best:
            b = left & -left
            left ^= b
            visit(n + 1, left & adj[b.bit_length() - 1])

    visit(0, mask)
    return best


class BinaryAlgebra:
    """Bit strings are vectors. table[i][j] is the product of basis vectors."""

    def __init__(self, table):
        self.m = len(table)
        self.table = table
        self.units = [1 << i for i in range(self.m)]
        assert all(len(row) == self.m and all(0 <= a < 1 << self.m for a in row)
                   for row in table)
        self.tested = 0

    def multiply(self, x, y):
        result = 0
        for i in bits(x):
            row = self.table[i]
            for j in bits(y):
                result ^= row[j]
        return result

    def minimum(self, f):
        mul = self.multiply
        rows = basis(mul(mul(f, x), f) for x in self.units)
        d = len(rows)
        assert d > 0
        columns = [[mul(x, y) for y in rows] for x in rows]
        # The pivot-coordinate functionals form a basis on the corner.
        generators = []
        for p in (x.bit_length() - 1 for x in rows):
            generators.append([sum(((z >> p) & 1) << i for i, z in enumerate(line))
                               for line in columns])
        current = [0] * d
        answer = d
        for step in range(1, 1 << d):
            gen = generators[(step & -step).bit_length() - 1]
            current = [a ^ b for a, b in zip(current, gen)]  # reflected Gray order
            answer = min(answer, len(basis(current)))
        self.tested += (1 << d) - 1
        assert answer > 0
        return answer

    def raw_flags(self):
        """Exhaust all nonzero idempotents, slices, and eligible flags."""
        mul = self.multiply
        ids = [x for x in range(1, 1 << self.m) if mul(x, x) == x]
        costs = [self.minimum(x) for x in ids]
        neighbors, small = [], []
        for f in ids:
            adjacent = 0
            inside = self.m
            for j, g in enumerate(ids):
                fg = mul(f, g)
                if not fg and not mul(g, f):
                    adjacent |= 1 << j
                elif fg == g and mul(g, f) == g:
                    inside = min(inside, costs[j])
            small.append(inside)
            neighbors.append(adjacent)

        @lru_cache(None)
        def pack(mask):
            return clique_size(neighbors, mask)

        counts = {}
        for v in range(1, self.m + 1):
            for t in range(1, self.m // v + 1):
                mask = sum(1 << i for i, (a, b) in enumerate(zip(small, costs))
                           if a <= v and b >= t * v)
                counts[v, t] = pack(mask)
        return len(ids), counts
