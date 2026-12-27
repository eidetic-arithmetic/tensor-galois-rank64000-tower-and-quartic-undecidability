"""Finite exact checks for Tensor-Origin. Run with Python 3.10+ and no packages."""

from bisect import bisect_left
from fractions import Fraction as F
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from math import isqrt


def sign(a):
    assert a != 0
    return 1 if a > 0 else -1


def jordan():
    u = w = F(1)
    squares = [0]
    for n in range(4096):
        assert (u, w) == (F(1, 2**n), F(n+1, 2**n))
        a = w / u
        if isqrt(a.numerator)**2 == a.numerator:
            squares.append(n+1)
            # Test the two-site inputs and the output map on all basis products.
            t = isqrt(a.numerator)
            basis = ((1, 0), (0, 1))
            for (s, x), (v, y) in product(basis, repeat=2):
                left = (s*v + (t*x)*(t*y), s*(t*y)+v*(t*x))
                right = ((u*s*v+w*x*y)/u, t*u*(s*y+v*x)/u)
                assert left == right
        u, w = u/2, (u+w)/2
    recovered = {(t-s-1)//2: s for s, t in zip(squares, squares[1:])}
    assert recovered == {i: i*i for i in range(64)}
    for x, y in product(range(32), repeat=2):
        assert recovered[x+y]-recovered[x]-recovered[y] == 2*x*y
    print("Jordan reading: 4096 steps, 64 square gaps, 1024 products.")


def rotation(a, b, den, count):
    # Use exact Gaussian integers with the common denominator den**t.
    x, y = 1, 0
    points, signs = [], []
    for t in range(1, count+1):
        x, y = a*x-b*y, b*x+a*y
        assert x*x+y*y == den**(2*t)
        s = sign(y)
        signs.append(s)
        # The upper semicircle represents the angle modulo pi.
        points.append((x*s, y*s))

    def compare(i, j):
        if i == j:
            return 0
        u, v = points[i]
        r, s = points[j]
        return sign(v*r-u*s)

    order = sorted(range(count), key=cmp_to_key(compare))
    rank = [None]*count
    for k, i in enumerate(order):
        rank[i] = k
    return rank, signs


def concordance(n):
    x, s = rotation(3, 4, 5, n)
    y, t = rotation(5, 12, 13, n)
    bit = [a*b for a, b in zip(s, t)]
    for j, i in combinations(range(n), 2):
        assert bit[i]*bit[j]*bit[i-j-1] == sign((x[i]-x[j])*(y[i]-y[j]))
    print(f"Concordance: all {n*(n-1)//2} pairs through index {n-1}.")
    return x, y


def finite_words(x, y, d=4):
    # Compute labels only when the finite prefix already certifies them.
    # A label's marker is its first hit, so extending the prefix cannot
    # change a certified marker. All coordinates here are exact ranks.
    n = len(x)
    in_order = sorted(range(d+1), key=y.__getitem__)
    tops = [y[j] for j in in_order]
    candidates = [[] for _ in in_order]
    for m in range(d+1, n):
        j = bisect_left(tops, y[m])
        if j <= d:
            candidates[j].append(m)

    @lru_cache(None)
    def markers(a, b):
        ms = []
        for js, label in zip(candidates, in_order):
            v = next((x[k] for k in js if a < x[k] < b), None)
            if v is None:
                return ()
            ms.append((v, label))
        return tuple(sorted(ms))

    def label(i, c):
        a = max((t for t in x[:i+1] if t < x[c]), default=None)
        b = min((t for t in x[:i+1] if t > x[c]), default=None)
        if c <= i or a is None or b is None:
            return None
        return max((p for p in markers(a, b) if p[0] < x[c]),
                   default=(-1, None))[1]

    # Search just the early record times. For each such time keep a bit
    # mask of all witnesses c for each possible label.
    depth = min(n, 64)
    masks = [[0]*(d+1) for _ in range(depth)]
    for i in range(1, depth):
        for c in range(i+1, n):
            j = label(i, c)
            if j is not None:
                masks[i][j] |= 1 << c

    certified = set()
    for z in range(n):
        times, current = [], -1
        for i, v in enumerate(x[:depth]):
            if current < v < x[z]:
                times.append(i)
                current = v
        for a, b in zip(times, times[1:]):
            for j, k in product(range(d+1), repeat=2):
                common = masks[a][j] & masks[b][k]
                if common:
                    c = (common & -common).bit_length()-1
                    assert (label(a, c), label(b, c)) == (j, k)
                    certified.add((j, k))
    assert len(certified) == (d+1)**2
    print(f"Records: every two-letter word on {d+1} labels certified by the actual rotations.")


def check_links():
    # All endpoints of the two edges lie in an interior 4 by 4 box.
    # Construct witnesses in a larger rational grid as in the proof.
    pts = list(product(range(2, 10, 2), repeat=2))

    def increases(u, v):
        return u[0] < v[0] and u[1] < v[1]

    edges = [(u, v) for u, v in product(pts, repeat=2) if increases(u, v)]
    for (u, v), (a, b) in product(edges, repeat=2):
        t = (12, 12)
        r = (1, 11)
        path = [(u, v), (u, (u[0]+1, 13)), (u, t), (r, t),
                (a, t), (a, (a[0]+1, 13)), (a, b)]
        assert all(increases(*e) for e in path)
        for (p, q), (p1, q1) in zip(path, path[1:]):
            assert (p == p1) != (q == q1)
            h, k = (q, q1) if p == p1 else (p, p1)
            assert (h[0]-k[0])*(h[1]-k[1]) < 0
    print(f"Orientation: {len(edges)**2} six-link paths with strict inequalities.")


if __name__ == "__main__":
    jordan()
    x, y = concordance(512)
    check_links()
    finite_words(x, y)
