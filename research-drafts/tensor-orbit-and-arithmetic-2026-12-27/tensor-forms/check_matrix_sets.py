"""Exhaustive small Cartesian experiments, exact vector spaces over F2."""

from collections import Counter
from fractions import Fraction

from matrix_sets import (bits, mask, coset, canonical, concatenate,
                         one_column_products)


def rank_mod(rows, prime):
    echelon = {}
    for row in rows:
        v = {i: a % prime for i, a in row.items() if a % prime}
        while v:
            i = min(v)
            if i not in echelon:
                z = pow(v[i], -1, prime)
                echelon[i] = {j: a * z % prime for j, a in v.items()}
                break
            c = v[i]
            for j, a in echelon[i].items():
                e = (v.get(j, 0) - a * c) % prime
                if e:
                    v[j] = e
                else:
                    v.pop(j, None)
    return len(echelon)


def rank_q(rows):
    echelon = {}
    for row in rows:
        v = {i: Fraction(a) for i, a in row.items() if a}
        while v:
            i = min(v)
            if i not in echelon:
                z = v[i]
                echelon[i] = {j: a / z for j, a in v.items()}
                break
            c = v[i]
            for j, a in echelon[i].items():
                e = v.get(j, 0) - a * c
                if e:
                    v[j] = e
                else:
                    v.pop(j, None)
    return len(echelon)


def all_sets():
    p = one_column_products()
    counts = Counter()
    for x in range(1, 1 << 16):
        c = canonical(x, 2, 2)
        if x == c:
            counts[bool(coset(x)[1] & 1)] += 1
        else:
            assert (coset(c)[1] & 1) == (coset(x)[1] & 1)
    print("two columns, 65535 sets, linear orbits by criterion", sorted(counts.items()))
    for x in range(1, 16):
        h, k = coset(x)
        assert p[x - 1][h - 1] == p[x - 1][k - 1]
        assert (len(set(p[x - 1])) == 15) == (k & 1 == 1)
    print("one-column sets 15, good", sum(coset(x)[1] & 1 for x in range(1, 16)))
    return p


def multisets(p):
    good = sum((coset(x)[1] & 1) << (x - 1) for x in range(1, 16))
    stats = Counter()
    rows = [Counter() for _ in p]
    for step in range(1, 1 << 15):
        support = step ^ (step >> 1)
        bit = (step & -step).bit_length() - 1
        sign = 1 if support >> bit & 1 else -1
        for i, row in enumerate(rows):
            col = p[i][bit]
            row[col] += sign
            if not row[col]:
                del row[col]
        rank = rank_mod(rows, 65537)
        if rank < 15:  # finite rank certificate suffices only for full rank
            rank = rank_q(rows)
        prediction = bool(support & good)
        if prediction:
            assert rank == 15
        else:
            # Verify each shear on the actual tuples independently.
            for j in bits(support):
                x = j + 1
                h, k = coset(x)
                assert h & 1 and not k & 1
                source = concatenate(x, h, 2)
                target = concatenate(x, k, 2)
                assert mask(a ^ ((a & 3) << 2) for a in bits(source)) == target
        stats[prediction, rank] += 1
    print("positive supports, criterion and rank on one-column inputs", sorted(stats.items()))




def universal():
    # w=2; low first column bit 0 and high second column bit 1 on the diagonal.
    y = mask(h for h in range(16) if (h & 9).bit_count() % 2 == 0)
    z = mask(h for h in range(16) if (h & 9).bit_count() % 2 == 1)
    seen = 0
    for x in range(1, 16):
        if coset(x)[1] & 1:
            continue
        b = next(j for j in (1, 2, 3)
                 if all((j & a).bit_count() % 2 == 1 for a in bits(x)))
        source = concatenate(x, y, 2)
        target = concatenate(x, z, 2)
        src_data = list(bits(source))

        def shear(a):
            xcol = a & 3
            return a ^ ((xcol if b & 1 else 0) << 2) ^ ((xcol if b & 2 else 0) << 4)

        assert mask(map(shear, src_data)) == target
        assert canonical(source, 3, 2) == canonical(target, 3, 2)
        seen += 1
    assert seen == 6
    assert canonical(y, 2, 2) != canonical(z, 2, 2)
    # The trace-one object itself detects no collision on smaller inputs.
    assert len({canonical(concatenate(x, z, 2), 3, 2) for x in range(1, 16)}) == 15
    print("trace pair kills", seen, "bad letters; trace-one needs two columns")


if __name__ == "__main__":
    multisets(all_sets())
    universal()
