"""Finite checks for Address-Cubes. No topology is assumed in these tests."""

from itertools import permutations, product
from math import comb
from random import Random

S3 = tuple(permutations(range(3)))
ONE = S3[0]


def mul(g, h):
    return tuple(g[j] for j in h)


def inv(g):
    return tuple(g.index(j) for j in ONE)


def matching():
    # X is a multisimplicial group of arrays of S3-valued functions,
    # with a face deleting the corresponding slice. The matching
    # family consists of boundary faces with the last slice dropped.
    random = Random(71673)
    tests = corrections = comparisons = 0
    for m in range(1, 7):
        for n in range(3):
            for _ in range(6):
                keys = tuple(product(range(n + 2), repeat=m))
                hidden = {x: random.choice(S3) for x in keys}
                fit = dict.fromkeys(keys, ONE)
                sequence = random.sample(range(m), m)
                for j, axis in enumerate(sequence):
                    # s_n duplicates the last remaining slice at n.
                    new_fit = {}
                    for x in keys:
                        y = list(x)
                        y[axis] = min(n, x[axis])
                        y = tuple(y)
                        delta = mul(hidden[y], inv(fit[y]))
                        if any(x[i] <= n for i in sequence[:j]):
                            assert delta == ONE
                        # The y slice in the discrepancy must come
                        # from the previous fit, so update in parallel.
                        new_fit[x] = mul(delta, fit[x])
                        corrections += delta != ONE
                    fit = new_fit
                    for x in keys:
                        if any(x[i] <= n for i in sequence[:j + 1]):
                            assert fit[x] == hidden[x]
                            comparisons += 1
                tests += 1
    print(f"Matching in S3: {tests} cubes through 6 directions, "
          f"{corrections} nonidentity corrections, {comparisons} faces checked")


def normalizations():
    # On address words a deletion is a retraction onto one face.
    # Work with the evaluation array on {0,1}^d, and check the
    # order-independent assertions for many noncommuting examples.
    random = Random(121223)
    tests = 0
    for m in range(1, 10):
        for _ in range(16):
            x = [random.choice(S3) for _ in range(1 << m)]
            mask = 0
            for bit in random.sample(range(m), m):
                mask |= 1 << bit
                x = [mul(a, inv(x[k & ~(1 << bit)]))
                     for k, a in enumerate(x)]
                assert all(a == ONE for k, a in enumerate(x)
                           if (k & mask) != mask)
                tests += len(x)
    print(f"Successive normalizations in S3: {tests} entries through 9 bits")


def parity():
    # Signed measures descend to four parity classes. Distinguish
    # obstruction by enumeration independently modulo 2, 4 and 6.
    for q in (2, 4, 6):
        image = {((a+b+c+d) % q, (c+d) % q, (b+d) % q, (b+c) % q)
                 for a, b, c, d in product(range(q), repeat=4)}
        allowed = {(t, x, y, z) for t, x, y, z in product(range(q), repeat=4)
                   if (x+y-z) % 2 == 0}
        assert image == allowed and (1, 0, 0, 1) not in image
        print(f"Parity modulo {q}: {len(image)} of {q**4} joint targets, "
              "exactly the even ones")


def separated():
    # Coefficients of w by address. Ignore the identity factor at 0.
    corners = 0
    for n in range(1, 17):
        a = [0] * (n + 1)
        for bits in range(1 << n):
            j = bits.bit_count()
            if j:
                a[j] += (-1) ** (n - j)
            corners += 1
        assert a[1:] == [(-1) ** (n-j)*comb(n, j) for j in range(1, n+1)]
        assert a[-1] == 1
        assert all(sum(v*j**t for j, v in enumerate(a)) == 0 for t in range(1, n))
    print(f"Endpoint separation: {corners} corners through depth 16, "
          "top coefficient 1 at each depth")


if __name__ == "__main__":
    matching()
    normalizations()
    parity()
    separated()
