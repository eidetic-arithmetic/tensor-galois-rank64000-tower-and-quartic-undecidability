"""Exact finite models of the tensor-divisor theorems.

Brauer classes over Q are represented by signed local invariants in Q/Z.
A coordinate such as "2" denotes a finite prime and "inf" the real place.
The user supplies valid places. No division-algebra tables are required.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod


def add(a, b):
    return {p: v for p in set(a) | set(b)
            if (v := (Q(a.get(p, 0))+Q(b.get(p, 0))) % 1)}


def negative(a):
    return {p: -Q(x) % 1 for p, x in a.items() if Q(x) % 1}


def order(a):
    return lcm(*(Q(x).denominator for x in a.values()))


class Datum:
    """Named sites are integers. An edge is an increasing tuple of sites."""
    def __init__(self, sizes, flow=None):
        self.sizes = {e: m for e, m in sizes.items() if m != 1}
        for e, m in sizes.items():
            if len(e) < 2 or tuple(sorted(set(e))) != e or not isinstance(m, int) or m < 1:
                raise ValueError("invalid support or size")
        self.flow = {e: add(a, {}) for e, a in (flow or {}).items() if add(a, {})}
        net = {}
        for e, a in self.flow.items():
            if len(e) != 2 or sum(a.values()) % 1 or (2*a.get("inf", 0)) % 1:
                raise ValueError("local invariants fail reciprocity or reality")
            if self.sizes.get(e, 1) % order(a):
                raise ValueError("index does not divide degree")
            i, j = e
            net[i] = add(net.get(i, {}), a)
            net[j] = add(net.get(j, {}), negative(a))
        if any(net.values()):
            raise ValueError("nonzero boundary")

    def __eq__(self, other):
        if not isinstance(other, Datum):
            return NotImplemented
        return self.sizes == other.sizes and self.flow == other.flow

    def __mul__(self, other):
        return Datum({e: self.sizes.get(e, 1)*other.sizes.get(e, 1)
                      for e in set(self.sizes) | set(other.sizes)},
                     {e: add(self.flow.get(e, {}), other.flow.get(e, {}))
                      for e in set(self.flow) | set(other.flow)})

    def quotient(self, by):
        sizes = {}
        for e in set(self.sizes) | set(by.sizes):
            sizes[e], r = divmod(self.sizes.get(e, 1), by.sizes.get(e, 1))
            if r:
                raise ValueError("nonintegral quotient size")
        return Datum(sizes, {e: add(self.flow.get(e, {}), negative(by.flow.get(e, {})))
                             for e in set(self.flow) | set(by.flow)})

    def power(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("expected a nonnegative integer power")
        return Datum({e: m**n for e, m in self.sizes.items()},
                     {e: {p: n*x for p, x in a.items()} for e, a in self.flow.items()})

    def rank(self, left):
        return prod(m for e, m in self.sizes.items()
                    if set(e) & set(left) and set(e)-set(left))


def rank3(rows):
    pivots = {}
    for row in rows:
        a = [v % 3 for v in row]
        for j, p in pivots.items():
            if a[j]:
                a = [(x-a[j]*y) % 3 for x, y in zip(a, p)]
        if any(a):
            j = next(i for i, v in enumerate(a) if v)
            pivots[j] = [x*a[j] % 3 for x in a]
    return len(pivots)


def sign_rows(lengths, N):
    """Construct full-support balanced rows spanning the orthogonal space."""
    if not lengths or (min(lengths) < 2 and tuple(lengths) != (1,)):
        raise ValueError("use [1] or a nonempty list of lengths >= 2")
    cells = list(product(*(range(n) for n in lengths)))
    t, extra = divmod(N, len(cells))
    if extra or t < 2 or t % 2:
        raise ValueError("need positive even replication")
    base = [1, -1]*(N//2)
    rows = [base]
    for b in range(0, N, t):
        for i in range(1, t):
            row = base[:]
            row[b+i-1], row[b+i] = row[b+i], row[b+i-1]
            rows.append(row)
    offsets = {cell: i*t for i, cell in enumerate(cells)}
    # Rectangles based at zero in each chosen pair of coordinates suffice.
    for i, j in combinations(range(len(lengths)), 2):
        for x in cells:
            if x[i] and x[j]:
                row = base[:]
                for a, b in product([0, 1], repeat=2):
                    v = list(x)
                    v[i] *= a
                    v[j] *= b
                    row[offsets[tuple(v)] + int(a == b)] *= -1
                rows.append(row)
    target = N-1-sum(n-1 for n in lengths)
    assert rank3(rows) == target
    assert all(set(r) == {-1, 1} and sum(r) == 0 for r in rows)
    return rows


def rational_network(rows, prime_pairs):
    """A pair of opposite places realizes each sign row by reciprocity."""
    if len(rows) != len(prime_pairs) or len(set(sum(map(tuple, prime_pairs), ()))) != 2*len(rows):
        raise ValueError("need disjoint pairs of finite primes")
    N = len(rows[0])
    sizes, flow = {}, {}
    for i in range(N):
        a = {}
        for r, (p, q) in zip(rows, prime_pairs):
            a[p] = Q(r[i], 3)
            a[q] = -a[p]
        for edge in [(0, i+1), (i+1, N+1)]:
            sizes[edge] = 3
            flow[edge] = a
    return Datum(sizes, flow)


def partitions(rows):
    """Independent exhaustive test of the global lengths for small N.

    Enumerate zero-sum subsets by Gray code, then all partitions into
    minimal nonempty ones. The output uses bitsets of whole paths.
    """
    n = len(rows[0])
    balances = [0]*len(rows)
    zeros = []
    last = 0
    for t in range(1, 1 << n):
        mask = t ^ (t >> 1)
        j = (mask ^ last).bit_length()-1
        sign = 1 if mask > last else -1
        for h, row in enumerate(rows):
            balances[h] = (balances[h]+sign*row[j]) % 3
        if not any(balances):
            zeros.append(mask)
        last = mask
    atoms = []
    for mask in sorted(zeros, key=int.bit_count):
        if not any(mask & a == a for a in atoms):
            atoms.append(mask)

    def split(mask):
        if not mask:
            yield ()
            return
        pivot = mask & -mask
        for a in atoms:
            if a & pivot and a & mask == a:
                for rest in split(mask ^ a):
                    yield (a,)+rest
    return list(split((1 << n)-1))


if __name__ == "__main__":
    for L in [(1,), (2, 3), (3,)]:
        rows = sign_rows(L, 12)
        print("requested", L, "rank", rank3(rows), "lengths",
              sorted(map(len, partitions(rows))))
