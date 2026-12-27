"""Compute the short cutoff and the independent C8 x (C2^5 : C5) census."""
from itertools import product
from math import gcd, lcm
from tame_degrees import Monoid, costs, divisors, factors


def prime(n):
    return n >= 2 and factors(n) == ((n, 1),)


def small():
    extra = []
    for p in filter(prime, range(2, 25)):
        for n in range(p, 25, p):
            for d in costs(p, 1, n, 0, 1, 24):
                if d != n:
                    extra.append((p, n, d))
    assert extra == [(2, 6, 8), (2, 18, 24), (3, 6, 9), (3, 12, 18)]
    print("all extra costs through 24:", extra)


def spaces():
    zero = frozenset([0])
    stack = [zero]
    found = {zero}
    while stack:
        U = stack.pop()
        yield U
        for v in range(1, 32):
            if v in U:
                continue
            W = U | {v^u for u in U}
            if W not in found:
                stack.append(W)
                found.add(W)


def rotate(x):
    return (x >> 4) | ((2*x) & 31)


def groups():
    # Every subgroup of P=C8 x C2^5 has projection d Z/8, kernel U, and
    # a lift (d,v) unique modulo U. A subgroup projecting to C5 in H can
    # be conjugated to contain the displayed C5 by Sylow conjugacy in H.
    # Then P0 must be invariant. Its distinct conjugates are indexed by
    # P / (P0 + fixed points of C5) since taking C5 invariants is exact.
    for U in spaces():
        stable = all(rotate(i) in U for i in U)
        for d in divisors(8):
            for v in range(32 if d < 8 else 1):
                if v != min(v^u for u in U):
                    continue
                P0 = {(d*j, u^(v if j%2 else 0)) for u in U for j in range(8//d)}
                yield P0, False, 1
                if stable and v^rotate(v) in U:
                    fixed_sum = {((a+h)%8, b^mask) for a, b in P0
                                 for h in range(8) for mask in (0, 31)}
                    yield P0, True, 256//len(fixed_sum)


def action_orbits(P0, full):
    left = {a for a, b in P0}
    a_gcd = len(left)
    # Orbit of (j,0) under translations and possible rotation.
    b_sizes = []
    for j in range(5):
        t = {(k, b >> k & 1) for a, b in P0 for k in (range(5) if full else [j])}
        b_sizes.append(len(t))
    return a_gcd, gcd(*b_sizes)


def census():
    prices = set()
    classes = total = eligible = 0
    for P0, full, count in groups():
        classes += 1
        total += count
        e = 1280//(len(P0)*(5 if full else 1))
        a, b = action_orbits(P0, full)
        if 9 % gcd(a, b):
            continue
        eligible += count
        # A row of sum 9 restricted to A spends any t satisfying
        # a | t and b | (9-t). Compute the progression of total A masses.
        step = lcm(a, b)
        spend = next(t for t in range(0, step, a) if (9-t)%b == 0)
        prices.add((e, e*spend, e*step))
    # The optional GAP census counts all conjugacy classes independently.
    assert (classes, total, eligible) == (7749, 7914, 3819)
    print("subgroup representatives, total, eligible:", classes, total, eligible)
    print("distinct progressions (orbit size, A mass, step):", sorted(prices))
    return prices


def counts(prices, limit=256):
    reachable = [set() for _ in range(limit+1)]
    reachable[0].add((0, 0))
    M, N = Monoid((16, 18, 20)), Monoid((8, 10))
    for i in range(limit+1):
        for x, z in reachable[i]:
            for e, val, step in prices:
                if i+e <= limit:
                    h = gcd(z, step)
                    reachable[i+e].add(((x+val)%h, h))
        local = bool(reachable[i])
        glob = i == 0 or any((4*i-x)%z == 0 for x, z in reachable[i])
        assert (local, glob) == (i in N, i in M)
    print("local and global spectra checked through", limit)
    print("missing global degrees:", [d for d in range(M.last+1) if d in N and d not in M])


def family():
    count = digits = 0
    for p, q, a, b in product((2, 3, 5, 7, 11, 13), (3, 5, 7, 11, 13, 17, 19),
                              range(2, 9), range(1, 8)):
        if p == q or b >= a or b*q < a+b or p**a*q > 180000:
            continue
        g, L = p**b, p**(a-b)
        # Divide all degrees by g. Sum the gaps from the least
        # representatives to avoid a full expansion at large parameters.
        full, restricted = Monoid([L, q]), Monoid([g*L, L+q, g*q])
        assert full.g == restricted.g == 1
        def genus(S):
            return sum(v//S.mod for v in S.first)
        assert restricted.last == g*L*q-L-q
        assert restricted.last in full
        assert 2*(genus(restricted)-genus(full)) == (g-1)*L*q
        count += 1
        if g*L*q <= 5000:
            for d in range(g*L*q+1):
                # Bounded by q choices for a fixed residue of u, then the
                # unique nonnegative shift mod g giving equal counts.
                u = (d*pow(L, -1, q)) % q
                v = (d-u*L)//q
                i = ((v-u)*pow(L+q, -1, g)) % g
                assert (d in full) == (v >= 0)
                assert (d in restricted) == (v >= i*L)
                digits += 1
    print("two-count families:", count, "individual membership checks:", digits)


if __name__ == "__main__":
    small()
    counts(census())
    family()
