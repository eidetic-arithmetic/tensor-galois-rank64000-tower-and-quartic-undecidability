"""Replay the construction in Tensor-Forcing. No local field enumeration."""
from collections import Counter
from itertools import permutations
from math import gcd
from random import Random

import forcing as f
from trace_groups import all_subgroups, compose
from correspondences import trivial


def partitions(n, start=1):
    if n == 0:
        yield ()
    for j in range(start, n+1):
        for rest in partitions(n-j, j):
            yield (j,)+rest


def cycles(sizes):
    # Simultaneous rotations and reflections on the disjoint orbits.
    shift = []
    flip = []
    for m in sizes:
        off = len(shift)
        shift.extend(off+(j+1) % m for j in range(m))
        flip.extend(off+(-j) % m for j in range(m))
    return tuple(shift), tuple(flip)


def wreath(k, m):
    # One translation and the rotation of all blocks.
    return (tuple((j+1) % k for j in range(k))+tuple(range(k, k*m)),
            tuple((j+k) % (k*m) for j in range(k*m)))


def small():
    tested = 0
    refused = 0
    for n in range(1, 7):
        P = list(permutations(range(n)))
        ids = {p: i for i, p in enumerate(P)}
        T = [[ids[compose(a, b)] for b in P] for a in P]
        inv = [r.index(0) for r in T]
        conj = [[T[T[i][j]][inv[i]] for j in range(len(T))] for i in range(len(T))]
        for subgroup, gens in all_subgroups(T, conj).items():
            G = tuple(P[j] for j in gens) or trivial(n)
            for k in range(1, n+1):
                if n % k:
                    continue
                try:
                    C = f.uniform(G, k)
                except ValueError as error:
                    assert n == 6 and k in (2, 3) and len(subgroup) % 60 == 0
                    assert "primitive degree" in str(error)
                    refused += 1
                else:
                    assert f.verify(G, k, C)
                    tested += 1
    assert refused == 28
    print("All subgroups in degrees 1..6 and all divisors:", tested,
          "matrices verified,", refused, "primitive cases outside the construction.")


def cyclic():
    tally = Counter()
    for n in range(1, 25):
        for parts in partitions(n):
            G = cycles(parts)
            for k in range(1, n+1):
                if n % k:
                    continue
                C = f.uniform(G, k)
                assert f.verify(G, k, C)
                kh = k*f.supported(n//k, k)
                B = gcd(kh, *parts)
                kind = ("identity" if kh == n else "fixed" if B == 1 else
                        "products" if B == kh else "mixed")
                tally[kind] += 1
    print("All orbit partitions through 24 with dihedral action and all divisors:",
          sum(tally.values()), dict(sorted(tally.items())))
    G = cycles([5, 1])
    C = f.uniform(G, 2)
    assert sum(C.values()) == 8 and min(map(min, C)) < 0
    print("5+1 signed example (row, multiplicity):", sorted(C.items()))
    C[next(iter(C))] += 1
    assert not f.verify(G, 2, C)


def cases():
    for k, m in [(2, 9), (4, 5), (6, 5), (9, 4), (12, 3)]:
        X = wreath(k, m)
        C = f.uniform(X, k)
        assert f.verify(X, k, C)
        print("Wreath", k, "x", m, "rows", sum(C.values()), "distinct", len(C))
    for k, m, sizes in [(15, 2, [12, 18]), (15, 4, [24, 36]), (6, 5, [10, 20]),
                        (14, 3, [18, 24]), (25, 6, [30, 120])]:
        blocks, D, counts = f.padding(k, m, sizes)
        X = cycles(sizes)
        C = f.uniform(X, k)
        assert f.verify(X, k, C)
        print("Mixed", k, "x", m, sizes, "preliminary", D, "identity copies", counts,
              "total", sum(C.values()), "distinct", len(C))


def large():
    rng = Random(215031)
    # Test the budget and every residue, without listing the input group.
    trials = expensive = 0
    maxbits = 0
    while trials < 20000:
        b = rng.randint(2, 30)
        k = b*rng.randint(2, 100)
        m = rng.randint(2, 250)
        if gcd(k, m) != 1:
            continue
        t = rng.choice([i for i in range(1, m+1) if m % i == 0])
        L = (k//b)*(m//t)
        cuts = [0]+sorted(rng.sample(range(1, L), rng.randint(1, min(8, L-1))))+[L]
        v = [y-x for x, y in zip(cuts, cuts[1:])]
        if gcd(*v) > 1:
            continue
        n = [b*t*i for i in v]
        parts, D, counts = f.padding(k, m, n)
        assert D == sum(c*(n[i]//r)**r for i, r, c in parts)
        assert D+sum(x*y for x, y in zip(n, counts)) == k**m
        assert all(c > 0 and c % b == 0 for c in counts)
        expensive += 2*D > k**m
        maxbits = max(maxbits, (k**m).bit_length())
        trials += 1
    print("Mixed padding trials:", trials, "above half budget:", expensive,
          "largest target in bits:", maxbits)
    assert f.force(3, [36]) == ((6561,), 9)
    assert f.force(6, [36, 90]) == ((36, 18**5), 18)
    assert f.force(2, [6, 10]) == ((8, 32), 2)


if __name__ == "__main__":
    small()
    cyclic()
    cases()
    large()
