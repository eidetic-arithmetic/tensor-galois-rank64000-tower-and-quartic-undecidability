"""Integer checks of the two directions of the one-circle decision criterion.

Use a long rational convergent for the angle. The checked strings are
strictly shorter than its final convergents. All errors use its denominator.
"""
from bisect import bisect_right
from itertools import product
from random import Random


def convergents(a):
    q, p = [1], [0]
    for b in a:
        q.append(b*q[-1]+(q[-2] if len(q) > 1 else 0))
        p.append(b*p[-1]+(p[-2] if len(p) > 1 else 1))
    return p, q


def digits(n, q):
    b = [0]*len(q)
    for j in range(len(q)-1, -1, -1):
        b[j], n = divmod(n, q[j])
    assert n == 0
    return b


def check(a, bound=3000):
    p, q = convergents(a)
    num, den = p[-1], q[-1]
    length = bisect_right(q, bound)
    assert length+4 < len(q)
    e = [abs(q[j]*num-p[j]*den) for j in range(length+2)]
    low = [0]*length
    record = den
    records = []
    order = []
    dd = []
    for n in range(bound+1):
        b = digits(n, q[:length])
        dd.append(b)
        assert b[0] < a[0]
        assert all(0 <= x <= a[j] and (x != a[j] or not b[j-1])
                   for j, x in enumerate(b))
        s = (n*num+num) % den-num
        assert sum(x*e[j]*(-1)**j for j, x in enumerate(b)) == s
        order.append((s, tuple((-1)**j*x for j, x in enumerate(b))))
        nearest = min(s % den, -s % den)
        if n and nearest < record:
            record = nearest
            records.append(n)
        partial = 0
        for i in range(length):
            tail = i == 0 or -e[i] < (-1)**i*s < e[i-1]
            assert tail == (partial == 0)
            if tail:
                low[i] = n
            assert n-low[i] == partial
            partial += q[i]*b[i]
    assert records == q[:length]
    assert sorted(order) == sorted(order, key=lambda z: z[1])

    # Tile the signed range, independently from the sampled order. At
    # every internal boundary the right neighbor must supply the prefix.
    levels = 0
    for i in range(1, length):
        cells = []
        for n in range(q[i]):
            change = e[i] if dd[n][i-1] else 0
            l = order[n][0]+(-1)**i*(-e[i])
            r = order[n][0]+(-1)**i*(e[i-1]-change)
            cells.append((min(l, r), max(l, r), n))
        cells.sort()
        assert cells[0][0] == -num and cells[-1][1] == den-num
        assert all(x[1] == y[0] for x, y in zip(cells, cells[1:]))
        assert all(l < order[n][0] < r for l, r, n in cells)
        assert [order[n][1] for _, _, n in cells] == sorted(t for _, t in order[:q[i]])
        levels += len(cells)

    maximum = 0
    rng = Random(105)
    tests = list(product(range(100), repeat=2))
    tests += [(x, rng.randrange(bound+1-x)) for x in range(bound+1)]
    for x, y in tests:
        c, cc = 0, 0
        for i in range(length-1, -1, -1):
            t = dd[x][i]+dd[y][i]-dd[x+y][i]
            c, cc = t+a[i]*c+cc, c
            maximum = max(maximum, abs(c))
        assert c == 0
    assert maximum <= 4
    print("partial quotients", a[:6], "records", len(records),
          "prefix cells", levels, "sums", len(tests), "max carry", maximum)


if __name__ == "__main__":
    for pattern in [[2]+[1]*40, [2, 3]*15, [3, 1, 1, 7, 1, 19]*6,
                    [2, 53, 1, 5041]*8, [111, 1, 23, 1, 8]*6]:
        check(pattern)
