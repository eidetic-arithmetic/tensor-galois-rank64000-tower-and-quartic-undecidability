"""Finite checks for the positive-density valuation test."""
from itertools import product
from math import gcd, isqrt


def val(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def valuations(p, m):
    D = {x for x in range(1, 401) if val(x, p) % m == 0}
    count = 0
    for x, y in product(D, repeat=2):
        if (x-y) % (p+1):
            continue
        if (p*x+y)//(p+1) in D and (x+p*y)//(p+1) in D:
            assert val(x, p) == val(y, p)
            count += 1
    print(f"p={p}, m={m}: {count} ordered edges within 1..400, all preserve valuation.")


def primes(p, h, m, limit=1301):
    A = [n for n in range(2, limit+1)
         if n != p and all(n % i for i in range(2, isqrt(n)+1))]
    edges = {a: set() for a in A}
    for a in A:
        for b in A:
            if a == b or (b-a) % (p+1):
                continue
            step = (b-a)//(p+1)
            if all(a+i*step in edges for i in range(1, p+1)):
                edges[a].add(b)
    linked = {a: {b: z for z in sorted(edges[a]) for b in sorted(edges[z])} for a in A}
    a = max(A, key=lambda a: len(linked[a]))
    B = linked[a]
    assert B.keys() - edges[a] - {a}
    for b, z in B.items():
        for u, v in [(a, z), (z, b)]:
            assert all((u*p+v) % (p+1) == 0 and (u*p+v)//(p+1) in edges
                       for u, v in [(u, v), (v, u)])
    sums = {x+y: (x, y) for x, y in product(B, repeat=2)}
    S = {x-y: sums[x]+sums[y] for x, y in product(sums, repeat=2)}
    g = gcd(*S)
    d = g//p**val(g, p)
    mod = p*g//d
    M = max(S)
    count = largest = 0
    for n in range(1, limit+1):
        s = val(n, p)
        if s % m:
            continue
        i = -s % h
        q = p**(s+i)
        c = d*(a*pow(n//p**s, -1, mod) % mod)
        target = (c*n//p**s - d*a)//p
        assert target % g == 0
        # First reach the target residue by a shortest walk modulo M.
        paths = {0: []}
        while target % M not in paths:
            old = len(paths)
            for r, path in list(paths.items()):
                for b in S:
                    paths.setdefault((r+b) % M, path + [b])
            assert len(paths) > old
        terms = paths[target % M]
        copies = (target-sum(terms))//M
        terms += [M if copies > 0 else -M]*abs(copies)
        largest = max(largest, len(terms))
        value = d*q*a
        for term in terms:
            y, z, u, v = (q*t for t in S[term])
            value += p*(y+z-u-v)
        assert value == c*n*p**i
        assert val(value, p) == val(q*a, p)
        count += 1
    print(f"p={p}, h={h}: anchor {a}, {len(edges[a])} neighbors, {len(B)} linked, "
          f"{len(S)} signed sums, gcd {g}, {count} witnesses with at most {largest} terms.")


if __name__ == "__main__":
    for p, h, m in ((2, 4, 2), (3, 6, 3)):
        valuations(p, m)
        primes(p, h, m)
