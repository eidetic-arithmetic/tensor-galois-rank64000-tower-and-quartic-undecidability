"""Check stacked ranks directly over F_2, independently counting quotient maps."""
from itertools import combinations, product
from collections import Counter


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def planes(n, r):
    for pivots in combinations(range(n), r):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p + 1, n) if j not in pivots]
        for mask in range(1 << len(free)):
            rows = [1 << i for i in pivots]
            for k in bits(mask):
                i, j = free[k]
                rows[i] |= 1 << j
            yield tuple(rows)


def linear(columns, x):
    y = 0
    for i in bits(x):
        y ^= columns[i]
    return y


def multiply(table, x, y):
    return linear([linear(row, y) for row in table], x)


def tensor(a, b):
    m = len(b)
    pairs = list(product(range(len(a)), range(m)))
    return [[sum(b[s][j] << (m * t) for t in bits(a[i][k]))
             for k, s in pairs] for i, j in pairs]


def observe(a, b):
    # Bases start with the unit. Rows are the scalar slices of left multiplication.
    r = tensor(a, b)
    p = tuple(i * len(b) for i in range(len(a)))
    q = tuple(range(len(b)))
    rows = {l: [sum(((l & x).bit_count() % 2) << j
                     for j, x in enumerate(row)) for row in r]
            for l in range(1 << len(r))}
    counts = []
    for d in range(min(len(a), len(b)) + 1):
        total = 0
        for plane in planes(len(r), d):
            f = [row for l in plane for row in rows[l]]
            if rank(f) == d and all(rank(x & sum(1 << i for i in axis)
                                         for x in f) == d for axis in [p, q]):
                total += 1
        counts.append(total)
    return counts


def surjections(a, b):
    # Maps by images of a basis. For each test at least one input has dim <= 2.
    count = 0
    for rest in product(range(1 << len(b)), repeat=len(a) - 1):
        columns = (1,) + rest
        if rank(columns) != len(b):
            continue
        count += all(linear(columns, z) == multiply(b, columns[i], columns[j])
                     for i, row in enumerate(a) for j, z in enumerate(row))
    return count


def main():
    k = [[1]]
    small = [k] + [[[1, 2], [2, t]] for t in (0, 2, 3)]  # dual, split, field
    # Upper triangular matrices in the basis I, E11, E12.
    tri = [[1, 2, 4], [2, 2, 4], [4, 0, 0]]
    tests = Counter()
    for a, b in product(small + [tri], repeat=2):
        if min(len(a), len(b)) > 2:
            continue
        expected = [1, surjections(a, k) * surjections(b, k)]
        if min(len(a), len(b)) == 2:
            expected.append(sum(surjections(a, c) * surjections(b, c)
                                // surjections(c, c) for c in small[1:]))
        assert observe(a, b) == expected
        tests["pairs"] += 1
        tests["planes"] += sum(1 for d in range(len(expected))
                               for _ in planes(len(a) * len(b), d))
    print(dict(tests))


if __name__ == "__main__":
    main()
