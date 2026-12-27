"""Small exact checks for Tensor-Hasse, using independent orbits and HNF."""
from collections import Counter
from math import gcd, lcm
from random import Random

import correspondences as c
import local_columns as local
from check_correspondences import validate, hnf_compare


def direct_gcd(inputs, Y, y):
    """Compute the stabilizer rather than dividing pair sizes."""
    X = c.disjoint_sum(inputs)
    group = [(tuple(range(len(X[0]))), tuple(range(len(Y[0]))))]
    seen = set(group)
    for a, b in group:
        for g, h in zip(X, Y):
            u = tuple(g[i] for i in a), tuple(h[j] for j in b)
            if u not in seen:
                seen.add(u)
                group.append(u)
    stab = [g for g, h in group if h[y] == y]
    return gcd(*(len({s[i] for s in stab}) for i in range(len(X[0]))))


def rows():
    rng = Random(12122026)
    tally = Counter()
    for _ in range(600):
        def example(n):
            return tuple(tuple(rng.sample(range(n),n)) for _ in range(2))
        inputs = [example(rng.randint(1,5))]
        Y = example(rng.randint(1,5))
        active = local.row_data(inputs, Y)
        assert all(g == direct_gcd(inputs, Y, V[0]) for V,g in active)
        M = local.row_matrix(inputs, Y)
        assert (M is not None) == all(g == 1 for _,g in active)
        if M is not None:
            assert all(sum(row) == 1 for row in M)
            assert all(M[y][x]==M[j][i] for Xg,Yg in zip(inputs[0],Y)
                       for x,i in enumerate(Xg) for y,j in enumerate(Yg))
        tally[M is not None] += 1
    print("Pair-orbit gcd vs explicit stabilizers:", sum(tally.values()),
          "agreements,", tally[True], "admitting signed rows.")


def prescriptions():
    A = ((1,0),(0,1))
    B = A[::-1]
    X = c.disjoint_sum([A,A])
    Z = c.disjoint_sum([A,A,B])
    data = [([X,Z],[A])]
    for d in range(1, 11):
        Y = local.local_test(data,d)
        got = local.global_test(data,d)
        assert bool(Y) == (d%2 == 0)
        assert bool(got) == (d%2 == 0 and d>=4)
        if got:
            r, [(Y,blocks)] = got
            assert r[-1] == 0
            validate([X,Z,A],Y,r,blocks)
            assert hnf_compare([X,Z,A],Y,r,1)
    print("C2^2, profiles (2A,2A+B ; A): local <2>, global <4,6>.")
    enlarged = [([X,Z],[c.trivial(1,2)])]
    r, [(Y,blocks)] = local.global_test(enlarged,2)
    assert r[-1] == 0 and any(row[0] for row in blocks[-1])
    validate([X,Z,c.trivial(1,2)],Y,r,blocks)
    assert hnf_compare([X,Z,c.trivial(1,2)],Y,r,1)
    print("Replacing the local input by one fixed point forces degree 2.")
    print("Shared margins", r, "and the zero-sum column", blocks[-1])

    W = c.disjoint_sum([A]*3)
    T = c.disjoint_sum([A]*4+[B])
    V = c.disjoint_sum([A]*5)
    split = [([W,T],[A]), ([Z,V],[A])]
    assert all(local.global_test([site],2) for site in split)
    assert local.local_test(split,2) and local.global_test(split,2) is None
    print("Two places with shared margins: each accepts 2 separately, joint global fails.")


def subgroup_exponents(m):
    """Enumerate all subgroups of C_(m^2) x C_m by their two generators.

    Projection to the first factor has generator a; the kernel has generator
    (0,c); the first generator lifts to (a,b). The final flag means J <= H.
    """
    for a in range(1,m*m+1):
        if (m*m) % a:
            continue
        for h in range(1,m+1):
            if m % h:
                continue
            for b in range(h):
                if (m*m//a)*b % h == 0:
                    exponent = lcm(m*m//a, m//gcd(m,b), m//h)
                    yield a*h, exponent, a % m == 0


def defects():
    cases = groups = failures = 0
    for m in range(2, 51):
        rad = 1
        for p in c.primes(m):
            rad *= p
        period = m**3 // rad
        candidates = set()
        for index, exponent, inside in subgroup_exponents(m):
            groups += 1
            candidates.add((index,exponent,inside))
        for d in range(m, 2*m**3+1, m):
            order = [inside for index,e,inside in candidates
                     if d % index == 0 and d*e % (m**3)]
            assert bool(order) == any(order) == (d % period != 0)
            failures += bool(order)
            cases += 1
    print("Identical degree monoids with failed fields: m=2..50,", groups,
          "subgroups,", cases, "degrees,", failures, "permitting a violation.")


if __name__ == "__main__":
    rows()
    prescriptions()
    defects()
