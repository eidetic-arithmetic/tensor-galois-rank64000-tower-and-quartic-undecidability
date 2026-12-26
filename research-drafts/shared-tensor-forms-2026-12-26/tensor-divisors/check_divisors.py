"""Regression tests independent of choosing a numerical splitting field."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import prod
from divisors import Datum, sign_rows, partitions, rational_network, rank3


def test_named():
    cases = [(1,), (2,), (3,), (6,), (2, 3)]
    rows = [sign_rows(L, 12) for L in cases]
    h = max(map(len, rows))
    primes = [p for p in range(2, 500) if all(p % i for i in range(2, p))]
    pairs = list(zip(primes[::2], primes[1::2]))[:h]
    networks = []
    for L, table in zip(cases, rows):
        table = table + [table[0]]*(h-len(table))
        x = rational_network(table, pairs)
        assert x.power(3) == Datum({e: 27 for e in x.sizes})
        assert x.power(2).quotient(x) == x
        assert sorted(map(len, partitions(table))) == list(L)
        for p in primes[:2*h]:
            first = sorted(v[p] for e, v in x.flow.items() if e[0] == 0)
            assert first == [Q(1,3)]*6+[Q(2,3)]*6
            assert all(x.flow[0, i] == x.flow[i, 13] for i in range(1, 13))
        networks.append(x)
    assert all(a != b for a, b in combinations(networks, 2))
    print("Common 12-path graph:", cases, "with", 2*h, "common active primes")
    for L, n in [((2, 2), 8), ((2, 2, 2), 16), ((3, 3), 18), ((2, 4), 16)]:
        assert sorted(map(len, partitions(sign_rows(L, n)))) == list(L)
    print("Repeated and unequal axis lengths: 4 additional exact enumerations")


def test_triangle():
    sizes = {(0,1): 2, (1,2): 2, (0,2): 2}
    a = {2: Q(1,2), "inf": Q(1,2)}
    x = Datum(sizes, dict.fromkeys(sizes, a))
    assert x*x == Datum(dict.fromkeys(sizes, 4))
    assert (x*x).quotient(x) == x
    try:
        Datum(sizes).quotient(x)
    except ValueError:
        pass
    else:
        raise AssertionError("degree-one quotient with quaternion class")
    assert all(x.rank({i}) == 4 for i in range(3))
    print("Quaternion triangle: nonsplit square root, split square, forbidden quotient")


def test_transport():
    """Check the dimensions from the defining linear equations over Q.

    Sparse column elimination in the ambient tensor space, independent
    of the labels formula. Columns are the actual matrix-unit actions.
    """
    cases = [[((0,1),2), ((0,1,2),2), ((1,2,3),2)],
             [((0,1,2,3),2), ((0,1,2),2), ((0,2,3),2)],
             [((0,1),2), ((2,3),2), ((1,3),3)]]
    count = 0
    for labels in cases:
        terms = []
        for values in product(*(range(m) for _, m in labels)):
            terms.append(tuple(tuple(z for z, (E, m) in zip(values, labels) if i in E)
                               for i in range(4)))
        def action(site):
            u = {x[site] for x in terms}
            for a,b in product(u, repeat=2):
                yield [x[:site]+(a,)+x[site+1:] for x in terms if x[site] == b]
        for k in range(2,5):
            for F in combinations(range(4), k):
                # Equalize the actions at F[0] and each other site.
                basis = {}
                nullity = 0
                for i in F:
                    for col in action(i):
                        v = {(j, row): Q(1 if i == F[0] else -1)
                             for j in F[1:] if i in (F[0], j) for row in col}
                        while v and min(v) in basis:
                            j = min(v)
                            a = v[j]
                            for s, b in basis[j].items():
                                v[s] = v.get(s, 0)-a*b
                                if not v[s]:
                                    del v[s]
                        if v:
                            j = min(v)
                            basis[j] = {s: x/v[j] for s, x in v.items()}
                        else:
                            nullity += 1
                expected = prod(m**(2 if len(E) == 2 else 1)
                                for E, m in labels if set(F) <= set(E))
                assert nullity == expected, (F, nullity, expected)
                count += 1
    print("Transport intersections over Q from matrix-unit equations:", count)


if __name__ == "__main__":
    test_named()
    test_triangle()
    test_transport()
