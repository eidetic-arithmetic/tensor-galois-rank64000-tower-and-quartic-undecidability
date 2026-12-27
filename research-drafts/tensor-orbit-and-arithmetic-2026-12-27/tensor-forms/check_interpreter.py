"""Exact replay of the fixed tensor interpreter and its finite charts."""

from fractions import Fraction
from functools import cache
from itertools import product

import sympy as sp

from interpreter import (
    Chart, Gaussian, InterpreterMachine, J, PRIMES, ROTATIONS, accepted_chart, b, bit,
    chart_hits, chart_operation, comparison, cosine_reduction, cross_witness, multiplication_tensor,
    rank_labels, recurrence, rotation_order, s, same_rank, scalar, scalar_prefix, signs,
    split_similitude, sum_witness, synthetic_chart, tail_totals, torus_cut, torus_sample,
    torus_value, unitary_similitude, values, verify_comparison,
)


def check_tensors():
    ratios = (Fraction(1), Fraction(2, 3), Fraction(7, 5), Fraction(23, 7), Fraction(31, 3))
    for a, b0 in product(ratios, repeat=2):
        h = unitary_similitude(a, b0)
        assert h * J == J * h and h.T * h == sp.Rational(a / b0) * sp.eye(4)
        assert verify_comparison(a, b0, comparison(a, b0, c=sp.Rational(5, 3), d=-2))
    try:
        unitary_similitude(-1)
    except ValueError:
        pass
    else:
        raise AssertionError("a negative ratio should have no real similitude")
    for a in (Fraction(-1), Fraction(-7, 3), Fraction(7, 12)):
        h = split_similitude(a)
        assert sp.simplify(h * J - J * h) == sp.zeros(4)
        assert sp.simplify(h.T * h - sp.Rational(a) * sp.eye(4)) == sp.zeros(4)
        hh = sp.diag(1, h)
        assert verify_comparison(a, 1, (hh, hh, hh))

    T = multiplication_tensor(Fraction(7, 3))
    zero = sp.zeros(5)
    for ls in ((1, 0, 0, 0), (1, -2, 3, 5), (0, 3, 0, 2)):
        low = sum((a * k for a, k in zip(ls, T[1:])), zero)
        assert low.rank() == 2 and low.nullspace()[0][0] == 0
        for a in (-2, 1, 7):
            assert (a * T[0] + low)[1:, 1:].rank() == 4

    # Opposite translations preserve all low slices. Their cross terms
    # cannot fit any one output linear functional in the scalar slice.
    left, right = sp.eye(5), sp.eye(5)
    v = sp.Matrix([1, -2, 3, 4])
    left[1:, 0], right[1:, 0] = v, -v
    assert all(left.T * t * right == t for t in T[1:])
    pulled = left.T * T[0] * right
    assert pulled[0, 1:] - pulled[1:, 0].T == 2 * sp.Rational(7, 3) * v.T

    # At a=0 the scalar slice has rank one, which never occurs at a!=0.
    assert multiplication_tensor(0)[0].rank() == 1
    print("Tensor comparisons: 25 rational similitudes and three split-field similitudes preserve every slice")
    print("Slice test: opposite translations preserve the rank-two slices but fail the scalar slice; the deleted boundary has rank one")


def check_recurrence():
    expected = (Gaussian(Fraction(3, 5), Fraction(4, 5)),
                Gaussian(Fraction(5, 13), Fraction(12, 13)),
                Gaussian(Fraction(15, 17), Fraction(8, 17)))
    assert ROTATIONS == expected
    assert tuple(p.norm() for p in PRIMES) == (5, 13, 17)
    assert all(r.norm() == 1 for r in ROTATIONS)
    assert len({r**e for r in ROTATIONS for e in (-2, -1, 1, 2)}) == 12
    p = recurrence()
    assert len(p) == 73 and p[0] == p[-1] == 1 and all(not x for i, x in enumerate(p) if i % 6)
    x = sp.Symbol("X")
    polynomial = sp.Poly.from_dict({(i,): q for i, q in enumerate(p) if q}, x, domain=sp.QQ)
    assert polynomial.gcd(polynomial.diff()).degree() == 0
    length = 216
    prefix = scalar_prefix(length)
    assert all(sum(a * b for a, b in zip(p, prefix[i:i + 73])) == 0 for i in range(length - 72))
    assert all(a and abs(a) <= 3 for a in prefix)
    for j in range(1, 37):
        assert prefix[6 * (j - 1):6 * j] == values(j)
        assert all(x.numerator % 2 and x.denominator % 2 for x in (s(h, j) for h in range(3)))
        assert signs(j) == tuple(bit(i) for i in range(6 * (j - 1), 6 * j))
    machine = InterpreterMachine()
    state = machine.initial()
    assert machine.output(tuple(3 * x for x in state)) == tuple(3 * m for m in machine.output(state))
    for i, a in enumerate(prefix):
        assert state[0] == a and state[-1] == 1
        if i % 31 == 0:
            assert machine.output(state) == multiplication_tensor(scalar(i))
        state = machine.step(state)
    print("Recurrence: the simple reciprocal annihilator has degree 72; the 73-register machine matches 216 exact readings")
    print("Rotations: prime norms 5,13,17, distinct multiplier phases, bounded entries, and the sixth-cut parity check all pass")


def check_cuts():
    for h, i, j in product(range(3), range(1, 13), range(1, 13)):
        v = s(h, i) - s(h, j)
        assert v == -2 * b(h, i + j) * b(h, i - j)
        assert rotation_order(h, i, j) == (v > 0) - (v < 0)
    triples = tuple(tuple(s(h, j) for h in range(3)) for j in range(1, 53))
    count = 0
    for i, j, h, greater in product(range(5), range(5), (1, 2), (True, False)):
        x, y = triples[i][0], triples[j][h]
        witness = cross_witness(triples, x, y, h, greater=greater)
        if witness is not None:
            count += 1
            assert (x > y if greater else x < y)
    assert count > 20
    addition_count = 0
    for i, j, k in product(range(4), repeat=3):
        x, y, z = triples[i][0], triples[j][0], triples[k][0]
        if sum_witness(triples, x, y, z) is not None:
            assert x + y > z
            addition_count += 1
    assert addition_count
    grid = tuple(Fraction(j, 8) for j in range(-7, 8))
    cube = tuple(product(grid, repeat=3))
    for p, q, r in ((Fraction(5, 8), Fraction(5, 8), Fraction(1, 2)),
                    (Fraction(-3, 8), Fraction(-3, 8), Fraction(1, 2)),
                    (Fraction(-1, 2), Fraction(3, 4), Fraction(-1, 4))):
        assert (sum_witness(cube, p, q, r) is not None) == (p + q > r)

    examples = ({(0, 0, 0): 2, (1, 2, 0): Fraction(3, 4), (1, 0, 2): Fraction(-2, 3)},
                {(2, 0, 0): 1, (0, 2, 0): -1, (1, 0, 1): Fraction(1, 9)})
    for poly, indices in product(examples, product(range(1, 5), repeat=3)):
        reading = [s(0, i) for i in indices]
        expected = sum(c * sp.prod(x**e for x, e in zip(reading, powers)) for powers, c in poly.items())
        reduction = cosine_reduction(poly, indices)
        assert expected == sum(c * s(0, i) for i, c in reduction.items())
    print(f"Sign cuts: 432 exact trigonometric comparisons, {count} finite cross witnesses, {addition_count} additive witnesses, and polynomial reductions")


def check_charts():
    first_samples, first, _ = synthetic_chart(6, distractors=2)
    second_samples, second, scale = synthetic_chart(8, labels=True)
    for samples, chart in ((first_samples, first), (second_samples, second)):
        assert accepted_chart(samples, chart)
        hits = chart_hits(samples, chart)
        assert all(tail <= bound for tail, bound in tail_totals(samples))
        delta = samples[chart.delta_index - 1]
        assert all(abs(u - k) < k * delta for k, (_, u) in enumerate(hits, 1))
        assert not accepted_chart(samples, Chart(chart.left, chart.right - 1, chart.center_index, chart.center_index))
    left = [u for _, u in chart_hits(first_samples, first)]
    right = [u for _, u in chart_hits(second_samples, second)]
    assert len(left) == 6 and len(right) == 8
    for (i, x), (j, y) in product(enumerate(left), enumerate(right)):
        assert same_rank(x, y) == (i == j)
    for (i, x), (j, y), (k, z) in product(enumerate(right, 1), repeat=3):
        assert chart_operation(x, y, z, "add") == (i + j == k)
        assert chart_operation(x, y, z, "multiply") == (i * j == k)
    assert rank_labels(second_samples, second, 8, scale) == tuple(range(1, 9))
    actual_prefix = tuple(s(0, i) for i in range(1, 26))
    assert all(a <= b for a, b in tail_totals(actual_prefix))

    class RotationPrefix:
        def __len__(self):
            return 42544

        @cache
        def point(self, index):
            return s(0, index + 1)

        def __getitem__(self, item):
            if isinstance(item, slice):
                return tuple(self.point(i) for i in range(*item.indices(len(self))))
            if not -len(self) <= item < len(self):
                raise IndexError(item)
            return self.point(item % len(self))

    genuine = Chart(2, 2, 42544, 1107)
    samples = RotationPrefix()
    assert accepted_chart(samples, genuine)
    assert tuple(i for i, _ in chart_hits(samples, genuine)) == (2,)
    print("Dense-order charts: exact synthetic prefixes of lengths 6 and 8 validate rank transfer, all 512 triples, and the original-index labels")
    print("Interval bound: all synthetic hits and the first 25 actual rotation samples satisfy the tail estimate")
    print("Actual rotation chart: L=R=2, center index 42544 and tolerance index 1107 pass every exact acceptance test")


def check_torus():
    count = 0
    for i, j, k, l in product(range(-2, 3), repeat=4):
        assert torus_cut(i, j, k, l) == (1 + torus_value(i, j) > torus_value(k, l))
        count += 1
    samples = tuple(torus_sample(j) for j in range(1, 65))
    assert len({s for _, s in samples}) == len(samples)
    for j, (i, s0) in enumerate(samples, 1):
        code = torus_value(i, j)
        assert 1 < code < 5 and s0 == (code - 3) / 2 and -1 < s0 < 1
        assert torus_value(i - 1, j) < 1 < 5 < torus_value(i + 1, j)
    assert min(s for _, s in samples) < Fraction(-9, 10) < Fraction(9, 10) < max(s for _, s in samples)
    print(f"Split torus: {count} exact cuts avoid the deleted curve, and 64 distinct normalized monomials lie in (-1,1)")


if __name__ == "__main__":
    check_tensors()
    check_recurrence()
    check_cuts()
    check_charts()
    check_torus()
