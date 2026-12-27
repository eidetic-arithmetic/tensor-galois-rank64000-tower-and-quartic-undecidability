"""Independent finite action and arithmetic checks for Tensor-Tame.tex."""
import json
from itertools import combinations, product
from math import gcd, lcm
from random import Random

from tame_degrees import (Monoid, costs, decide, divisors, local_choices,
                          selections, verify)


def valpart(x, p):
    z = 1
    while x % p == 0:
        z *= p
        x //= p
    return z


def tame_indices(q, e, f, u, p):
    """Enumerate all subgroups in a finite tame cover and compute their orbits.

    tau sends (i,j) to (i+1,j), sigma acts by q on i and rotates j,
    translating by -u on return. Indices refer to the cover, which need
    not act faithfully. No geometric-sum valuations or lambda formula used.
    """
    m = e*f
    sigma = tuple(((q*i-u*(j == f-1)) % e)*f+(j+1)%f
                  for i in range(e) for j in range(f))
    # Exact order of the shift in this action (possibly 1).
    F = 1
    unseen = set(range(m))
    while unseen:
        i = min(unseen)
        z = 0
        while i in unseen:
            unseen.remove(i)
            z += 1
            i = sigma[i]
        F = lcm(F, z)
    assert pow(q, F, e) == 1%e
    for t in divisors(F):
        # Binary powering of the actual permutation.
        z, cur, shift = t, sigma, list(range(m))
        while z:
            if z%2:
                shift = [cur[i] for i in shift]
            cur = [cur[i] for i in cur]
            z //= 2
        for d in divisors(e):
            for v in range(d):
                # <tau^d, tau^v sigma^t> has inertia index d iff its
                # (F/t)-th power is in <tau^d>.
                s = pow(q, t, d)
                carry = 0
                for _ in range(F//t):
                    carry = (s*carry+v) % d
                if carry:
                    continue
                labels = [-1]*m
                sizes = []
                for start in range(m):
                    if labels[start] != -1:
                        continue
                    labels[start] = start
                    stack = [start]
                    count = 0
                    while stack:
                        i = stack.pop()
                        count += 1
                        for j in ((i+d*f)%m, (shift[i]+v*f)%m):
                            if labels[j] == -1:
                                labels[j] = start
                                stack.append(j)
                    sizes.append(count)
                good = [h for h in sizes if h % p]
                yield d*t, min(good) if good else None


def covered(steps, targets):
    return all(any(x%y == 0 for y in steps) for x in targets)


def check_top():
    tests = groups = 0
    for p, w in product((2, 3, 5, 7), (1, 2)):
        for m in range(1, 34):
            if m%p == 0:
                continue
            for e in divisors(m):
                f = m//e
                for u in range(e):
                    obs = list(tame_indices(p**w, e, f, u, p))
                    groups += len(obs)
                    assert all(h is not None for _, h in obs)
                    for b in (1, 2):
                        got = sorted({idx*p**(b*h) for idx, h in obs})
                        predicted = costs(p, w, m*p**b, 0, f)
                        assert covered(got, predicted)
                        if u == 1 % e:
                            assert covered(predicted, got)
                    tests += 1
    return tests, groups


def check_away():
    tests = groups = 0
    for p, q in product((2, 3, 5, 7), (2, 3, 4, 5, 7, 8, 9, 11)):
        if not q%p:
            continue
        order = next(t for t in range(1, p) if pow(q, t, p) == 1)
        for n in range(p, 43, p):
            a = valpart(n, p)
            for e in divisors(n):
                if gcd(e, q) > 1:
                    continue
                for u in range(e):
                    obs = list(tame_indices(q, e, n//e, u, p))
                    groups += len(obs)
                    indices = [idx for idx, h in obs if h is not None]
                    pure = min(idx for idx in indices if valpart(idx, p) == idx)
                    assert a <= pure <= a*a
                    assert covered(indices, (order*a, pure))
                    assert covered((order*a, pure), indices)
                    if n%order:
                        assert pure == a
                    if e == a and u == 1 and n%order == 0 and order > 1:
                        assert pure == a*a
                    tests += 1
    return tests, groups


def partitions(n, lo=1):
    if n == 0:
        yield []
    for i in range(lo, n+1):
        for tail in partitions(n-i, i):
            yield [i, *tail]


def sums(steps, bound):
    # Elementary incremental closure, independent of the bit-set code.
    reached = {0}
    for i in range(1, bound+1):
        if any(i-x in reached for x in steps):
            reached.add(i)
    return frozenset(reached)


def slow_choices(p, w, n, cap):
    answers = set()
    for partition in partitions(n):
        options = [[costs(p, w, j, s, f, p*cap) for s, f in selections(p, j)]
                   for j in partition]
        for choices in product(*options):
            ans = sums(set().union(*choices), p*cap)
            answers.add(sum(1 << (x//p) for x in ans if x%p == 0))
    return {m for m in answers if not any(y != m and y & m == y for y in answers)}


def test_decisions():
    # Allowing a part prime to p makes the local monoid all of N.
    # Include those partitions in the slow reference computation.
    checks = 0
    for (p, w), cap in product(((2, 1), (2, 3), (3, 1), (5, 2)), (8, 25)):
        for n in range(p, 13, p):
            got = local_choices(p, w, (n,), cap)
            assert set(got) == slow_choices(p, w, n, cap)
            checks += 1
    count = yes = 0
    for length in (2, 3, 4):
        for vals in combinations(range(2, 14), length):
            if gcd(*vals) != 1:
                continue
            for p, w in ((2, 1), (2, 3), (3, 1), (5, 1)):
                gens = [p*x for x in vals]
                answer = decide(gens, (w,), 1)
                again = decide(gens, (w,), 1, fast=False)
                assert (answer is None) == (again is None)
                for cert in [answer, again]:
                    if cert:
                        assert verify(json.loads(json.dumps(cert)), gens, (w,), 1)
                count += 1
                yes += answer is not None
    return checks, count, yes


def independent_decision(gens, p, A, places, order):
    # Build every union of transitive lists on a degree partition and
    # intersect across places, with no domination pruning.
    G = p**A
    scaled = [x//G for x in gens]
    bound = max(scaled)**2*G
    target = sums(gens, bound)
    away = {i for i in range(0, bound+1, G)}
    for o in range(2, order+1):
        if order%o:
            continue
        for b in range(A+1):
            pool = sums((o*G, p**b*G), bound)
            if set(gens) <= pool:
                away &= pool
    if away == target:
        return True
    limit = max(away-target)
    states = {frozenset(away-target)}
    for w in places:
        bags = {frozenset()}
        for n in gens:
            if n > limit:
                continue
            choices = set()
            for part in partitions(n//p):
                opts = [{costs(p, w, p*i, s, f, limit) for s, f in selections(p, p*i)}
                        for i in part]
                for combination in product(*opts):
                    choices.add(frozenset().union(*combination))
            bags = {c|b for c in choices for b in bags}
        masks = {sums(steps, limit) for steps in bags}
        states = {a & b for a in masks for b in states}
        if frozenset() in states:
            return True
    return False


def joint_checks():
    rand = Random(5391)
    count = yes = 0
    for p, A, order in ((2, 1, 1), (2, 2, 1), (2, 3, 1), (3, 1, 2),
                        (3, 2, 2), (5, 1, 4), (7, 1, 6)):
        for places in ((1,), (2, 1), (3, 2)):
            for _ in range(8):
                while True:
                    a = sorted(rand.sample(range(2, 8), 2))
                    if gcd(*a) == 1:
                        break
                gens = [x*p**A for x in a]
                cert = decide(gens, places, order)
                assert (cert is not None) == independent_decision(gens, p, A, places, order)
                if cert:
                    assert verify(cert, gens, places, order)
                count += 1
                yes += cert is not None
    return count, yes


def check_examples():
    assert 56 not in Monoid(costs(2, 1, 42, 0, 3))
    assert 56 in Monoid(costs(2, 1, 42, 0, 1))
    assert costs(2, 1, 42, 0, 3) == (42, 384, 392, 2**21)
    assert decide((24, 30, 36, 88, 94, 100, 128)) is None
    assert decide((12, 18, 64)) is not None
    cases = 0
    for j in (1, 2, 3):
        gens = [d for i in range(j+1) for d in
                (3*7**i * 2**(7**(j-i)), 49**i * 2**(3*7**(j-i)))]
        for w in range(1, 19):
            got = decide(gens, (w,))
            assert (got is not None) == (w%3 != 0)
            if got:
                assert verify(got, gens, (w,))
            cases += 1
    for r, t, l in ((3, 1, 7), (3, 3, 73), (3, 4, 13),
                    (5, 2, 11), (7, 1, 127), (11, 1, 23)):
        gens = [2*r*l, r*2**l, l*l*2**r, 2**(l*r)]
        for w in range(1, 49):
            got = decide(gens, (w,))
            assert (got is not None) == (w%t == 0 and w//t%r != 0)
            if got:
                assert verify(got, gens, (w,))
            cases += 1
    return cases


if __name__ == "__main__":
    print("tame tops: actions %d, subgroups %d" % check_top())
    print("away from p: actions %d, subgroups %d" % check_away())
    print("unpruned partitions %d, shortcut comparisons %d, successes %d" %
          test_decisions())
    print("unpruned joint comparisons %d, successes %d" % joint_checks())
    print("ground field cases:", check_examples())
    print("dyadic list at degree 42:", costs(2, 1, 42, 0, 3))
    for gens in [(42, 384, 392), (110, 10240, 3872, 2**55)]:
        print("degree %d, allowed residue degrees through 16:" % gens[0],
              [w for w in range(1, 17) if decide(gens, (w,))])
