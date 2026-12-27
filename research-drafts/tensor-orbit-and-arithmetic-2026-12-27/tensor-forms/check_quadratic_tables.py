"""Independent finite checks of quadratic comparison table realizations."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm
from random import Random

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from quadratic_tables import (
    basis_terms, binomial_vector, cyclotomic_norm_parameters, different_arguments, local_invariant_plan,
    pairing_exponent, period_bound, same_argument, simplex_points,
)


def repeat_table(table, old, new, rank):
    return {a: table[tuple(x % old for x in a)] for a in product(range(new), repeat=rank)}


def replay_same(result, objects, table, modulus, rank, *, samples=()):
    assert result.possible
    for argument in (*product(range(result.period_checked), repeat=rank), *samples):
        residue = tuple(n % modulus for n in argument)
        colors = dict(zip(objects, table[residue]))
        for i, j in product(objects, repeat=2):
            assert result.family.equal(i, argument, j) == (colors[i] == colors[j])


def test_diagonal():
    objects = ("ref", "quadratic")
    table = {(i,): (0, int(i in (2, 3))) for i in range(4)}
    inverse = same_argument(objects, 1, 4, table, real=False, reference="ref")
    replay_same(inverse, objects, table, 4, 1, samples=((-101,), (997,), (-3,), (-2,)))
    assert inverse.family.period == 4 and inverse.family.orders == (2,)
    assert inverse.family.polar("quadratic", (1,), (1,)) == (1,)
    assert not same_argument(objects, 1, 4, table, mode="linear").possible
    assert not same_argument(objects, 1, 4, table, mode="real").possible
    assert not same_argument(objects, 1, 4, table, split_exponent=2).possible
    assert not same_argument(objects, 1, 4, table, split_exponent=6).possible
    assert same_argument(objects, 1, 4, table, split_exponent=4).possible
    for declared in (8, 12, 16):
        duplicate = same_argument(objects, 1, declared, repeat_table(table, 4, declared, 1),
                                  real=False, reference="ref")
        assert duplicate.family.orders == inverse.family.orders
        replay_same(duplicate, objects, table, 4, 1)
    odd_diagonal = {(i,): (0, int(i == 2)) for i in range(3)}
    assert same_argument(objects, 1, 3, odd_diagonal, real=False, split_exponent=3).possible
    assert tuple(period_bound(e, 2) for e in (2, 3, 4, 5, 6)) == (4, 3, 8, 5, 12)
    print("Diagonal bound: binom(n,2) mod 2 survives periods 4,8,12,16 and c=4, but fails at c=2 and c=6")


def test_mixed_and_real():
    objects = (0, 1)
    table = {(a, b): (0, a * b) for a, b in product(range(2), repeat=2)}
    result = same_argument(objects, 2, 2, table, real=False, split_exponent=2)
    replay_same(result, objects, table, 2, 2)
    assert result.family.polar(1, (1, 0), (0, 1)) == (1,)
    assert result.family.polar(1, (1, 0), (1, 0)) == (0,)
    assert not same_argument(objects, 2, 2, table, real=False, mode="linear").possible

    exceptional = {a: (0, int(a == (1, 1, 1))) for a in product(range(2), repeat=3)}
    assert not same_argument(objects, 3, 2, exceptional, real=False).possible
    combined = same_argument(objects, 3, 2, exceptional, real=True, reference=0)
    real_only = same_argument(objects, 3, 2, exceptional, real=True, mode="real", reference=0)
    assert combined.family.orders == ()
    replay_same(combined, objects, exceptional, 2, 3)
    replay_same(real_only, objects, exceptional, 2, 3)
    assert not same_argument(objects, 3, 2, exceptional, real=False, mode="real").possible

    odd = {(i,): (0, int(i != 0)) for i in range(3)}
    assert not same_argument(objects, 1, 3, odd, mode="real").possible
    odd_inverse = same_argument(objects, 1, 3, odd, mode="linear", reference=0)
    replay_same(odd_inverse, objects, odd, 3, 1)
    assert odd_inverse.family.exponent == 3 and odd_inverse.period_checked == 3
    print("Mixed polar and parity: off-diagonal 2-torsion survives; a single excluded parity needs labels; odd periods reach both parities")


def test_cross():
    objects = ("reference", "curve")
    table = {(i, (a,)): (0 if i == "reference" else (a * (a - 1) // 2) % 2)
             for i, a in product(objects, range(4))}
    result = different_arguments(objects, 1, 4, table, real=False, reference="reference")
    assert result.possible and result.family.orders == (2,)
    assert not different_arguments(objects, 1, 4, table, real=False, mode="linear").possible
    assert not different_arguments(objects, 1, 4, table, real=False, split_exponent=2).possible
    for i, j, a, b in product(objects, objects, range(-7, 8), range(-7, 8)):
        family = result.family
        assert family.equal(i, (a,), j, (b,)) == (table[i, (a % 4,)] == table[j, (b % 4,)])
        assert family.arithmetic("reference", (a,)) == (0,)
    separate = {(i, (a,)): i for i, a in product(objects, range(2))}
    words = different_arguments(objects, 1, 2, separate, real=False, mode="linear")
    assert words.possible and not words.family.equal("curve", (9,), "reference", (-3,))
    impossible = dict(separate)
    impossible["reference", (1,)] = "extra"
    try:
        different_arguments(objects, 1, 2, impossible, reference="reference")
    except ValueError:
        pass
    else:
        raise AssertionError("reference allowed to change comparison class")
    print("Cross-argument tables: periodicity generators, separating free quotient, constant reference, and negative lifts replay exactly")


def test_hom_and_embedding():
    assert pairing_exponent(2, (((1,),),), (1,)) == 2
    assert pairing_exponent(4, (((1,),),), (3,)) == 2
    assert pairing_exponent(4, (((-1,),),), (3,)) == 4
    for modulus, units, actions in (
            (8, (7,), (((0, 1), (1, 0)),)),
            (8, (3, 5), (((1, 0), (0, 1)), ((-1, 0), (0, -1)))),
            (12, (5,), (((0, 1), (1, 0)),)),
            (12, (5, 7), (((1, 1), (0, -1)), ((-1, -1), (0, 1))))):
        direct = lcm(*(lcm(*(modulus // gcd(x, modulus) for x in v))
                       for v in product(range(modulus), repeat=2)
                       if all(all((sum(x * y for x, y in zip(row, v)) - u * v[i]) % modulus == 0
                                  for i, row in enumerate(m)) for m, u in zip(actions, units))))
        assert pairing_exponent(modulus, actions, units) == direct
    orders, c = (8, 9, 10), 12
    plan = local_invariant_plan(orders, c)
    for vector in product(*(range(n) for n in orders)):
        invariants = [Fraction(vector[i] % order, order) for i, order, _, _ in plan]
        assert all(m * v == 0 or (m * v).denominator == 1
                   for m, v in zip((o for _, o, _, _ in plan), invariants))
        assert all((c * x) % m == 0 for x, m in zip(vector, orders)) == all(
            mixed % v.denominator == 0 for (_, _, mixed, _), v in zip(plan, invariants))
        assert all((c // 2 * x) % m == 0 for x, m in zip(vector, orders)) == all(
            diagonal % v.denominator == 0 for (_, _, _, diagonal), v in zip(plan, invariants))
    cyclic = tuple(cyclotomic_norm_parameters(m) for m in (2, 3, 4, 6))
    assert cyclic == ((3, 2), (7, 2), (5, 2), (7, 3))
    for m, (conductor, inert) in zip((2, 3, 4, 6), cyclic):
        kernel = {pow(s, m, conductor) for s in range(1, conductor)}
        # Direct quotient group traversal, independent of the constructor.
        assert len(kernel) == (conductor - 1) // m
        assert next(i for i in range(1, m + 1) if pow(inert, i, conductor) in kernel) == m
    print("Fixed-kernel bounds: modular equivariant Hom matches brute force; independent finite-place pairs model C and 2C")
    print("Split toric realization over Q: explicit cyclotomic conductors and inert primes for orders 2,3,4,6 verified")


def test_stencil_and_random():
    for degree, rank in product((1, 2), range(1, 4)):
        a = (-2,) * rank
        period = 3
        rows = [binomial_vector(tuple(x + period * y for x, y in zip(a, z)), degree)
                for z in simplex_points(rank, degree)]
        full = [binomial_vector(tuple(x + period * y for x, y in zip(a, z)), degree)
                for z in product(range(-2, 4), repeat=rank)]
        assert len(rows) == len(basis_terms(rank, degree))
        assert hermite_normal_form(sp.Matrix(rows).T) == hermite_normal_form(sp.Matrix(full).T)

    rng = Random(419)
    count = 0
    for degree, real in product((1, 2), (False, True)):
        for _ in range(8):
            objects = (0, 1, 2)
            terms = basis_terms(1, degree)
            coefficients = {i: [rng.randrange(4) for _ in terms] for i in objects}
            labels = {(i, p): rng.randrange(2) for i, p in product(objects, range(2))}
            use_labels = real and degree == 2

            def color(i, n):
                x = sum(a * b for a, b in zip(coefficients[i], binomial_vector((n,), degree))) % 4
                return (x, labels[i, n % 2]) if use_labels else x

            modulus = period_bound(4, degree)
            table = {(n,): tuple(color(i, n) for i in objects) for n in range(modulus)}
            candidate = same_argument(objects, 1, modulus, table, mode="linear" if degree == 1 else "quadratic", real=real)
            replay_same(candidate, objects, table, modulus, 1, samples=((-211,), (57,), (311,)))
            count += 1
    print(f"Newton stencil: simplex and full integer lattices agree through rank 3; {count} generated finite-group tables invert exactly")


if __name__ == "__main__":
    test_diagonal()
    test_mixed_and_real()
    test_cross()
    test_hom_and_embedding()
    test_stencil_and_random()
