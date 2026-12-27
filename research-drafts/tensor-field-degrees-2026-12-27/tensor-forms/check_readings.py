"""Scalar, tower, CRT, kernel and reference checks for Tensor-Readings.tex."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
import json
from random import Random

from linear_readings import Readings, dot, kernel, value


def solve_scalars(b, qs, e, blocks):
    """All lifts x in Q/Z of the invariants at each original letter type."""
    assert len(qs) == len(blocks)
    for q, orbit in zip(qs, blocks):
        assert sum(orbit) == b*q and all(e*t % (b*q) == 0 for t in orbit)
    h = gcd(*(t for orbit in blocks for t in orbit))
    # Some combinations of primes require h to be computed across ALL sets.
    assert b%h == 0
    vals = []
    for i in range(len(blocks)):
        # h = gcd(t) implies all solutions have denominator dividing b h.
        scale = b*h
        candidates = set(range(scale))
        for j, orbit in enumerate(blocks):
            for t in set(orbit):
                indicated = (e*t//(b*qs[i]))*h if j == i else 0
                candidates = {k for k in candidates if (t*k-indicated)%scale == 0}
        vals.append({Fraction(k, scale) for k in candidates})
    return h, vals


def local_profiles(p, a, qs, trials, rand):
    """Subgroups defined by coordinate divisibilities in the shift quotient.

    The shift image is the module of tables with equal totals. For the
    surjection put all non-origin entries on axes and balance at the origin.
    A subgroup here restricts each entry to p^z. Intersect its cyclic
    rotations with any subgroup preserving the divisibilities.
    """
    b = p**a
    Q = prod(qs)
    for _ in range(trials):
        rot = [rand.choice((True, False)) for _ in qs]
        powers = []
        for q, cyclic in zip(qs, rot):
            if cyclic or rand.randrange(2):
                powers.append([rand.randrange(a+1)]*q)
            else:
                powers.append([rand.randrange(a+1) for _ in range(q)])
        # Index in the equal-total submodule by counting fibers of the sums.
        high = max(map(min, powers))
        et = high + sum(sum(row)-min(row) for row in powers)
        assert et >= 0
        e = p**et * prod(q for q, cyclic in zip(qs, rot) if not cyclic)
        assert (b**(sum(qs)-len(qs)+1)*Q) % e == 0
        blocks = []
        for q, cyclic, row in zip(qs, rot, powers):
            sizes = []
            for j, z in enumerate(row):
                complement = min(row[:j]+row[j+1:])
                # Allowed j-th projection equals the intersection with the
                # sum of remaining entries and permitted equal totals.
                image = b//p**max(z, min(high, complement))
                sizes.extend([image]*(b//image))
            if cyclic:
                assert len(set(sizes)) == 1
                sizes = [q*sizes[0]]*(b//sizes[0])
            blocks.append(sizes)
        yield e, blocks


def check_local():
    rand = Random(711803)
    total = eligible = unique = 0
    for p, a in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        b = p**a
        qs = (7, 11, 13)
        for e, blocks in local_profiles(p, a, qs, 1000, rand):
            total += 1
            h, lifts = solve_scalars(b, qs, e, blocks)
            choices = [i for i, orbit in enumerate(blocks) if any(t%p for t in orbit)]
            assert (h == 1) == bool(choices)
            if not choices:
                continue
            eligible += 1
            unique += len(choices) == 1
            for j in choices:
                assert e%(b*qs[j]) == 0 or e%(b**qs[j]) == 0
                for i, values in enumerate(lifts):
                    if i != j:
                        assert all(e*t%(b*b) == 0 for t in blocks[i])
                        assert values == {Fraction(0)}
                    else:
                        target = pow(qs[j], -1, b)*(e//b)%b
                        assert values == {Fraction(target, b)}
    return total, eligible, unique


def check_towers():
    qs = (7, 11)
    tests = 0
    for p, a in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)):
        b = p**a
        lab = Readings(b, qs)
        # The large auxiliary prime in the local existence proof matters
        # only by its residue in the scalar equations. Use 101 here.
        for c in range(1, a):
            W = b*qs[1]*101
            counts = [[b*qs[0]], [p**c]*(b//p**c)+[b]*(qs[1]-1)]
            h, lifts = solve_scalars(b, qs, W, counts)
            assert h == p**c and all(len(row) == h for row in lifts)
            assert {h*x % 1 for x in lifts[1]} == {Fraction(101*h, b)%1}
            for l in range(c+1):
                nh = p**(c-l)
                rows = [[b*qs[0]], [nh]*(b//nh)+[b]*(qs[1]-1)]
                h2, later = solve_scalars(b, qs, W*p**l, rows)
                assert h2 == nh
                for copies in range(1, 26):
                    m = p**l*copies
                    v, = lab.extend((101*h%b,), m, {b:h}, {b:h2})
                    assert {copies*h2*x % 1 for x in later[1]} == {Fraction(v, b)}
                    assert v == copies*h*101 % b
                    tests += 1
    return tests


def raw_counts(target, weights):
    if len(weights) == 1:
        if target % weights[0] == 0:
            yield (target//weights[0],)
    else:
        for x in range(target//weights[-1]+1):
            for r in raw_counts(target-weights[-1]*x, weights[:-1]):
                yield r+(x,)


def check_degrees():
    decisions = fields = forced = 0
    for g in (2, 3, 4, 6, 10, 12):
        lab = Readings(g, (11, 13, 17))
        for d in range(g, 900+g, g):
            raw = {b:{t[1:] for t in raw_counts(d//b, lab.q)} for b in lab.parts}
            possible = {b:{tuple(y%b for y in t) for t in choices} for b, choices in raw.items()}
            for x in lab.vectors():
                good = all(tuple(y*(g//b)%b for y in x) in possible[b] for b in lab.parts)
                cert = lab.witness(d, x)
                assert good == (cert is not None)
                if good:
                    assert lab.recover(d, json.loads(json.dumps(cert))) == x
                    fields += 1
                decisions += 1
        for x in lab.vectors():
            high = g*((lab.threshold+g-1)//g)
            for i in range(8):
                assert lab.witness(high+g*i, x) is not None
    for g, qs in ((2, (11, 13, 17)), (3, (17, 19, 29)), (4, (101, 103, 131)),
                  (6, (2267, 2269, 2339)), (2, (101, 103, 113, 131, 137))):
        lab = Readings(g, qs)
        assert lab.marked_singletons()
        for x in lab.vectors():
            d = lab.mark(x)
            for b in lab.parts:
                assert list(raw_counts(d//b, qs)) == [tuple(g//b*v for v in (1, *x))]
            forced += 1
    return decisions, fields, forced


def check_modules():
    report = []
    for g in (2, 3, 4, 6, 8, 9, 10, 12):
        vectors = list(product(range(g), repeat=2))
        # All subgroups by adjoining one element to any known subgroup.
        zero = frozenset([(0, 0)])
        known = {zero}
        stack = [zero]
        while stack:
            S = stack.pop()
            for v, w in vectors:
                if (v, w) in S:
                    continue
                J = frozenset(((x+i*v)%g, (y+i*w)%g) for i in range(g) for x, y in S)
                if J not in known:
                    known.add(J)
                    stack.append(J)
        rows = {r:frozenset(kernel([r], 2, g)) for r in vectors}
        matrices = {rows[r] & rows[s]:(r, s) for r, s in product(vectors, repeat=2)}
        assert set(matrices) == known
        for S, matrix in matrices.items():
            for m in range(1, g+1):
                colon = {x for x in vectors if tuple(m*y%g for y in x) in S}
                assert colon == rows[tuple(m*y%g for y in matrix[0])] & rows[
                    tuple(m*y%g for y in matrix[1])]
        report.append((g, len(known)))
    return report


def reference(g, mods, columns):
    # The column (a,b) maps y in P to (ay,by). Ambient group is P^2.
    orders = mods*2
    P = list(product(*(range(m) for m in mods)))
    V = list(product(*(range(m) for m in orders)))
    images = [[tuple(t*x%i for t in col for x, i in zip(y, mods)) for y in P]
              for col in columns]
    size = len(columns)
    price = {x:None for x in V}
    for mask in range(1 << size):
        avail = {(0,)*len(orders)}
        for j, image in enumerate(images):
            if mask >> j & 1:
                continue
            avail = {tuple((u+v)%m for u, v, m in zip(x, y, orders))
                     for x in avail for y in image}
        for x in set(V)-avail:
            if price[x] is None or price[x] > mask.bit_count():
                price[x] = mask.bit_count()
    chars = [tuple(a*(g//m) for a, m in zip(v, orders)) for v in V]
    weights = [(sum(any(dot(c, x, g) for x in im) for im in images), c) for c in chars]
    for x in V:
        actual = min((w for w, c in weights if dot(x, c, g)), default=None)
        assert actual == price[x]
    return len(V)*(1 << size)


def six_columns():
    lab = Readings(2, (11, 13, 17))
    A = [(1, 0), (0, 1), (1, 1), (1, 1), (0, 1), (0, 1)]
    rows = []
    for x in lab.vectors():
        d = lab.mark(x)
        vals = [dot(y, x, 2) == 0 for y in [(1, 0), (0, 1), (1, 1)]]
        rows.append((d, ''.join(map(str, x)), sum(value(A, x, 2)), vals, lab.witness(d, x)))
    assert [t[0] for t in sorted(rows, key=lambda row:row[2])] == [22, 48, 82, 56]
    return rows


if __name__ == "__main__":
    print("local actions: %d, eligible %d, unique type %d" % check_local())
    print("tower lifts and changes of ambiguity:", check_towers())
    print("CRT degree decisions %d, witnesses %d, singleton marks %d" % check_degrees())
    print("all subgroups equal actual matrix kernels (modulus, count):", check_modules())
    columns = [(1, 0), (0, 1), (2, 0), (0, 3), (1, 1)]
    refs = [reference(g, mods, columns) for g, mods in
            [(2, (2,)), (4, (2, 4)), (6, (2, 3)), (12, (3, 4))]]
    print("reference membership comparisons:", sum(refs))
    print("six-column example:")
    for row in sorted(six_columns(), key=lambda row:row[2]):
        print(*row)
