"""Exhaustive check of the opposite-pair argument for the finite-place theorem.

Each site's letters are two pairs: 0,1 and 2,3. Complementing every
low bit is the common involution. A pattern is a choice of one pair
per site, subject to the even parity rule. A lift picks one of the
four complementary pairs of edges of that pattern.
"""
from collections import Counter
from itertools import combinations, product


def maps():
    # The order-eight permutation group preserving an unordered pair system.
    for swap, f, g in product(range(2), repeat=3):
        perm = tuple(2*(pair ^ swap)+(letter ^ (f, g)[pair])
                     for pair, letter in product(range(2), repeat=2))
        yield perm, f ^ g


def supports():
    patterns = [p for p in product(range(2), repeat=3) if sum(p) % 2 == 0]
    for count in range(1, 5):
        for present in combinations(patterns, count):
            if any(len(set(column)) != 2 for column in zip(*present)):
                continue
            for signs in product(range(4), repeat=count):
                edges = set()
                for (x, y, z), b in zip(present, signs):
                    a = 2*x, 2*y+(b//2), 2*z+(b%2)
                    edges.add(a)
                    edges.add(tuple(v ^ 1 for v in a))
                assert all(set(col) == set(range(4)) for col in zip(*edges))
                yield edges


def check():
    groups = Counter()
    for support in supports():
        changed = [False]*3
        size = 0
        for triple in product(list(maps()), repeat=3):
            (a, b, c), signs = zip(*triple)
            if not all((a[i], b[j], c[k]) in support for i, j, k in support):
                continue
            size += 1
            for r, (permutation, sign) in enumerate(triple):
                assert all(permutation[permutation[i]] == i for i in range(4))
                if sign:
                    changed[r] = True
        assert not all(changed)
        groups[len(support), size, sum(changed)] += 1
    for (n, size, odd), count in sorted(groups.items()):
        print(f"{n} edges, group order {size}, {odd} sites with an odd action: {count} supports")
    print("Supports checked", sum(groups.values()))


if __name__ == "__main__":
    check()
