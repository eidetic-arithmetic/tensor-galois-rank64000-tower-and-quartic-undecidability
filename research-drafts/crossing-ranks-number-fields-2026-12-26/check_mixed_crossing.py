"""Finite consistency tests for the local mixed-prime crossing theorem.

Enumerate all binary homogeneous shift-invariant tensors for a small
three-prime instance. Check the arithmetic of the unbalanced-prime
factorization independently for all zero-sum quadruples modulo 30.
No class field theory or general rank theorem is assumed in the tests.
"""
from itertools import combinations, product
from math import gcd, lcm


def order(value, modulus):
    return modulus // gcd(value, modulus)


def pair_bound(degrees, i, j):
    k = 6 - i - j  # {i, j, k} = {1, 2, 3}
    return lcm(degrees[0] * degrees[k], degrees[i] * degrees[j])


def check_arithmetic(modulus=30, factors=(2, 3, 5)):
    assert lcm(*factors) == modulus
    count = 0
    for triple in product(range(modulus), repeat=3):
        a = (*triple, (-sum(triple)) % modulus)
        d = tuple(order(x, modulus) for x in a)
        for i, j in combinations((1, 2, 3), 2):
            k = 6 - i - j
            parts = 1
            for power in factors:
                b = tuple(order(x, power) for x in a)
                if b[0] * b[k] == b[i] * b[j]:
                    parts *= b[0] * b[k]
                else:
                    parts *= order(a[0] + a[i], power) * order(a[0] + a[j], power)
            assert parts == pair_bound(d, i, j), (a, i, j, parts)
            count += 1
    return count


def binary_rank(rows):
    basis = {}
    for x in rows.values():
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def ranks(support, modulus):
    result = {}
    for i in (1, 2, 3):
        j, k = sorted({1, 2, 3} - {i})
        rows = {}
        for x in support:
            row = (x[0], x[i])
            col = x[j] * modulus + x[k]
            rows[row] = rows.get(row, 0) | (1 << col)
        result[i] = binary_rank(rows)
    return result


def check_tensors():
    # Classes 1/2 ± 1/3 and 1/2 ± 1/5, in units of 1/30.
    modulus, a = 30, (25, 5, 21, 9)
    d = tuple(order(x, modulus) for x in a)
    assert d == (6, 6, 10, 10) and pair_bound(d, 2, 3) == 900
    # Supports are unions of entire shift orbits of a single total degree.
    pending = set(product(*(range(0, modulus, modulus // n) for n in d)))
    grouped = {}
    while pending:
        x = next(iter(pending))
        orbit = {tuple((xi + t * ai) % modulus for xi, ai in zip(x, a))
                 for t in range(modulus)}
        pending -= orbit
        grouped.setdefault(sum(x) % modulus, []).append(orbit)
    count, minimum = 0, None
    for block in grouped.values():
        for size in range(1, len(block) + 1):
            for selected in combinations(block, size):
                r = ranks(set.union(*selected), modulus)
                for i, j in combinations((1, 2, 3), 2):
                    assert r[i] * r[j] >= pair_bound(d, i, j), r
                value = r[2] * r[3]
                minimum = value if minimum is None else min(value, minimum)
                count += 1
    assert count == 450 and minimum == 900
    return count, minimum


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks execute.")
    print(f"Checked {check_arithmetic()} mixed-prime arithmetic identities.")
    n, least = check_tensors()
    print(f"Checked all {n} nonzero binary tensors in the specified family.")
    print(f"Minimum product over cuts 13 and 14 was {least}.")
