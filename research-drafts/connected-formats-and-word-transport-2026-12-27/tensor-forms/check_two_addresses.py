"""Finite replays for The first nonabelian layer of tagged words."""

from collections import Counter
from itertools import product
from math import comb
from random import Random


def project(data, mapping):
    """[a_g,b_h] coordinates, with zero as the root."""
    out = Counter()
    for (g, h), v in data.items():
        if mapping[g-1] and mapping[h-1]:
            out[mapping[g-1], mapping[h-1]] += v
    return out


def torsion():
    checks = 0
    for m in range(2, 8):
        for mapping in product(range(4), repeat=3):
            for g, h in product((1, 2, 3), repeat=2):
                y = project({(g, h): 1 if g == h else m}, mapping)
                for i, j in y:
                    assert i == j or y[i, j] % m == 0
                for i in (1, 2, 3):
                    assert y[i, i] % m == int(g == h and mapping[g-1] == i)
                checks += 1
        assert project({(1, 2): m}, (1, 1)) == {(1, 1): m}
    print(f"Diagonal quotient: {checks} maps on generators, moduli 2 through 7")


def evaluate(word, mask):
    """Two commuting address coordinates and noncommuting word letters."""
    linear, quadratic = Counter(), Counter()
    for h, x, increments, tag, sign in word:
        x += sum(c for i, c in enumerate(increments) if mask >> i & 1)
        if not (h or x):
            continue
        gen = h, x, tag
        for old, value in linear.items():
            quadratic[old, gen] += sign * value
        if sign < 0:
            quadratic[gen, gen] += 1
        linear[gen] += sign
    return quadratic


def moment(gen, degree):
    h, x, tag = gen
    factor = comb(x, degree) if x >= 0 else (-1)**degree * comb(-x+degree-1, degree)
    return (tag + 1) * (factor if degree else h)


def mixed():
    rng = Random(472093)
    tests = nonzero = nonlinear = 0
    for n in range(1, 8):
        for _ in range(12):
            word = [(rng.randint(-1, 1), rng.randint(-2, 2),
                     tuple(rng.randint(-1, 1) for _ in range(n)),
                     rng.randrange(3), rng.choice((-1, 1))) for _ in range(6)]
            combined = Counter()
            for mask in range(1 << n):
                q = evaluate(word, mask)
                coefficient = (-1)**(n - mask.bit_count())
                for key, value in q.items():
                    combined[key] += value * coefficient
            combined = {k: v for k, v in combined.items() if v}
            nonzero += bool(combined)
            nonlinear += any(a != b for a, b in combined)
            for d in range(n):
                for e in range(n-d):
                    value = sum(c * moment(a, d) * moment(b, e)
                                for (a, b), c in combined.items())
                    assert value == 0
                    tests += 1
    print(f"Quadratic differences: {tests} vanishing moments, "
          f"{nonzero} nonzero tensors, {nonlinear} with mixed terms")


def supports():
    # A central commutator on linear combinations of indices.
    # Include coincident indices and nontrivial coefficients.
    rng = Random(54173)
    checks = 0
    for _ in range(140):
        size = 6
        keep = [{j for j in range(size) if rng.randrange(2)} for _ in range(5)]
        factors = [([rng.randint(-3, 3) for _ in range(size)],
                    [rng.randint(-3, 3) for _ in range(size)]) for _ in range(3)]
        def term(i, j):
            return sum(a[i] * b[j] for a, b in factors)
        data = [{(i, j): term(i, j) if {i, j} <= s else rng.randint(-9, 9)
                 for i, j in product(range(size), repeat=2)} for s in keep]
        glued = {}
        for i, j in product(range(size), repeat=2):
            values = {w[i, j] for s, w in zip(keep, data) if {i, j} <= s}
            assert len(values) <= 1
            glued[i, j] = next(iter(values), 0)
        for s, w in zip(keep, data):
            assert all(glued[i, j] == w[i, j] for i, j in product(s, repeat=2))
            checks += len(s)**2
    print(f"Central assembly: {checks} prescribed entries with five readings")


if __name__ == "__main__":
    torsion()
    mixed()
    supports()
