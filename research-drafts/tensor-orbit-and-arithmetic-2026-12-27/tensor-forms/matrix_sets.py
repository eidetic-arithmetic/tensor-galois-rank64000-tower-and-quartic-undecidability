"""Closed sets of binary columns under changes of basis on the domain.

A tuple of columns is an integer using w bits per column, low column first.
A nonempty subset is the bit mask of its tuples. No row changes.
"""

from functools import lru_cache
from itertools import product


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def span(values):
    out = {0}
    for a in values:
        out |= {x ^ a for x in out}
    return out


def mask(vectors):
    return sum(1 << v for v in set(vectors))


def coset(x):
    a, *rest = bits(x)
    h = span(u ^ a for u in rest)
    return mask(h), mask(u ^ a for u in h)


def concatenate(x, y, width):
    """width = w * number of columns on the left."""
    return sum(x << (b << width) for b in bits(y))


def apply_linear(x, columns):
    out = 0
    for i in bits(x):
        out ^= columns[i]
    return out


@lru_cache(None)
def permutations(n, w):
    answer = []
    for columns in product(range(1, 1 << n), repeat=n):
        if len(span(columns)) != 1 << n:
            continue
        perm = []
        for x in range(1 << (w * n)):
            rows = tuple((x >> (j * w)) & ((1 << w) - 1) for j in range(n))
            perm.append(sum(apply_linear(c, rows) << (w * j) for j, c in enumerate(columns)))
        answer.append(tuple(perm))
    return tuple(answer)


def canonical(x, n, w):
    values = list(bits(x))
    return min(sum(1 << p[v] for v in values) for p in permutations(n, w))


def one_column_products(w=2):
    n = 1 << (1 << w)
    return [[canonical(concatenate(x, y, w), 2, w) for x in range(1, n)]
            for y in range(1, n)]
