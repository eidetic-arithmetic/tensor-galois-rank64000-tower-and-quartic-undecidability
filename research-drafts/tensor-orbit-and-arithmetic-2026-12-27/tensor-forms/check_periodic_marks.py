"""Independent fixed-point and cycle checks for universal periodic sets."""

from collections import Counter
from itertools import product
from random import Random

from periodic_marks import (
    construct, cycle_partition_bound, cyclic_virtual_mark, divisors, inflate, least_modulus, minimize_tiny,
    rational_indicator, slopes,
)


def literal_cycles(permutation):
    counter = Counter()
    seen = set()
    for i in range(len(permutation)):
        if i in seen:
            continue
        first, length = i, 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = permutation[i]
        assert i == first
        counter[length] += 1
    return dict(counter)


def literal_cycles_through_generator(witness, n, order):
    q = witness.q
    step = q // order
    generator = step % q, *(step * a % q for a in n)
    permutation = witness.permutation(generator)
    assert len(permutation) == witness.size
    assert set(permutation) == set(range(witness.size))
    return literal_cycles(permutation)


def verify(data, colors, *, materialize=False):
    domain = tuple(slopes(data.q, data.r))
    lookup = {}
    for n in domain:
        full = data.cycle_type(n)
        prior = lookup.setdefault(colors[n], full)
        assert prior == full
        assert sum(length * count for length, count in full.items()) == data.size
        for order in divisors(data.q):
            expected = data.cycle_type(n, order)
            assert all(order % length == 0 for length in expected)
            assert expected.get(1, 0) == data.mark(n, order)
            if order < data.q:
                assert expected == data.cycle_type(domain[0], order)
            if materialize:
                assert literal_cycles_through_generator(data, n, order) == expected
    assert len({tuple(sorted(v.items())) for v in lookup.values()}) == len(lookup)


def check_virtual():
    tests = 0
    for q, r in ((2, 2), (4, 1), (6, 1), (8, 1), (9, 2), (12, 1)):
        domain = tuple(slopes(q, r))
        for n in domain:
            indicator = rational_indicator(q, r, n)
            for m, d in product(domain, divisors(q)):
                assert cyclic_virtual_mark(q, r, indicator, m, d) == int(d == q and m == n)
                tests += 1
    print(f"Rational Burnside projectors: {tests} exact marks across prime and composite moduli")


def check_composite():
    cases = (
        (4, 1, (0, 0, 0, 1), 8, 16, ({2: 4, 4: 2}, {1: 8, 4: 2})),
        (6, 1, (0, 1, 0, 1, 0, 1), 6, 12, ({2: 3, 3: 2}, {1: 6, 6: 1})),
        (4, 1, (0, 0, 1, 1), 4, 8, ({2: 2, 4: 1}, {1: 4, 4: 1})),
    )
    for q, r, codes, scale, count, cycles in cases:
        table = dict(zip(slopes(q, r), codes))
        data = construct(q, r, table)
        assert (data.scale, data.size) == (scale, count)
        assert tuple(data.cycle_type(next(n for n in table if table[n] == c)) for c in (0, 1)) == cycles
        assert all(data.mark(n, q) == data.scale * data.codes[c] + data.top_shift for n, c in table.items())
        verify(data, table, materialize=True)
        optimum = minimize_tiny(q, r, table)
        assert optimum.size == count and minimize_tiny(q, r, table, ceiling=count - 1) is None
        verify(optimum, table)

    # Exact divisibility of the coefficient in D/H_(even,2).
    singleton = {(n,): int(n == 3) for n in range(4)}
    for scale in (1, 2, 4, 12):
        try:
            construct(4, 1, singleton, scale=scale)
        except ValueError as exc:
            assert "positive multiple of 8" in str(exc)
        else:
            raise AssertionError("a nonintegral orbit coefficient was accepted")
    twice = construct(4, 1, singleton, scale=16)
    assert twice.size == 32 and sorted(orbit.multiplicity for orbit in twice.orbits) == [2, 4]
    shifted = construct(4, 1, singleton, codes={0: -9, 1: -8})
    assert shifted.orbits == construct(4, 1, singleton).orbits and shifted.top_shift == 72
    assert cycle_partition_bound(6, 2) == 12

    parity = {(a, b): (a + b) % 2 for a, b in slopes(4, 2)}
    compact = construct(4, 2, parity)
    assert len(compact.vertical) == 8 and compact.size == cycle_partition_bound(4, 2) == 2
    assert construct(4, 2, parity, compress=False).size > compact.size
    verify(compact, parity, materialize=True)
    constant = dict.fromkeys(slopes(6, 2), "one")
    verify(construct(6, 2, constant), constant, materialize=True)
    assert construct(6, 2, constant).size == 1
    print("Composite constructions: q=4 singleton has sharp scale 8 and size 16; q=6 parity needs 12 points")
    print("Vertical quotients: a rank-two q=4 parity table uses just two points, with exact cycle types")


def check_unrestricted():
    distinct = {(n,): n for n in range(4)}
    baseline = construct(4, 1, distinct)
    optimized = construct(4, 1, distinct, optimize=True)
    minimum = minimize_tiny(4, 1, distinct)
    assert (baseline.size, optimized.size, minimum.size) == (32, 24, 10)
    assert minimize_tiny(4, 1, distinct, ceiling=9) is None
    assert [minimum.mark((n,), 4) for n in range(4)] == [6, 4, 2, 0]
    assert sorted(len(k) for k, m in minimum.stabilizers for _ in range(m)) == [4, 4, 8]
    verify(minimum, distinct)
    # Use the theorem as an oracle in additional moderately small cases.
    rng = Random(1349)
    for q, r in ((4, 2), (6, 2), (8, 1), (9, 1), (12, 1)):
        table = dict((n, rng.randrange(3)) for n in slopes(q, r))
        obj = construct(q, r, table, optimize=True)
        verify(obj, table)
    print("Unrestricted optimizer: q=4 with four classes drops from 32 to 24 by code ordering, then to the sharp size 10 with a noncyclic stabilizer")


def quotient_map(prime, q):
    group = set(range(1, prime))
    for g in sorted(group):
        orbit = (pow(g, i, prime) for i in range(prime - 1))
        values = {a: i % q for i, a in enumerate(orbit)}
        if set(values) == group:
            assert all(values[a * b % prime] == (values[a] + values[b]) % q for a, b in product(group, repeat=2))
            assert set(values.values()) == set(range(q))
            return values
    raise AssertionError("the prime units did not have a primitive generator")


def check_extensions():
    original = {(0,): 0, (1,): 1}
    source = construct(2, 1, original)
    for q in (4, 8, 16):
        colors = {(i,): i % 2 for i in range(q)}
        small, projected = least_modulus(q, 1, colors)
        assert small == 2 and projected == original
        extended = inflate(source, q)
        verify(extended, colors, materialize=True)
        assert extended.size == source.size == 2
    bad = inflate(source, 6)
    assert bad.cycle_type((0,), 2) != bad.cycle_type((1,), 2)

    # Two coprime-conductor realizations of the same quotient C4 x C4.
    q4 = construct(4, 1, {(i,): i for i in range(4)}, optimize=True)
    for l, p in ((5, 13), (17, 29)):
        a, b = quotient_map(l, 4), quotient_map(p, 4)
        for n in range(4):
            projected = next(x for x in a if a[x] == 1), next(y for y in b if b[y] == n)
            assert literal_cycles(q4.permutation((a[projected[0]], b[projected[1]]))) == q4.cycle_type((n,))
    # For the vertical even-first-coordinate extension, all intersections
    # with H_n are the common order-two restrictions.
    assert len({tuple(sorted(q4.cycle_type((i,), 2).items())) for i in range(4)}) == 1
    print("Extensions: inflation through moduli 4,8,16 preserves all proper restrictions, but modulus 6 does not; two coprime conductor pairs give the same C4² data")


if __name__ == "__main__":
    check_virtual()
    check_composite()
    check_unrestricted()
    check_extensions()
