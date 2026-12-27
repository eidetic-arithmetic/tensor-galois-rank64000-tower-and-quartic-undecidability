"""Independent exact signed-regular checks for packet and minor kernels."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import sympy as sp

from kernel_packets import (
    PacketCertificate, SemilatticeGroups, matrix_packet_test, packet_test, trace_projection, verify_packet,
)


def meet_product(moduli, *, scramble=False):
    choices = [tuple((None, *range(n))) for n in moduli]
    labels = list(product(*choices))
    if scramble:
        Random(418).shuffle(labels)
    indices = {a: i for i, a in enumerate(labels)}

    def multiply(a, b):
        return tuple(None if x is None or y is None else (x + y) % n
                     for x, y, n in zip(a, b, moduli))

    table = tuple(tuple(indices[multiply(a, b)] for b in labels) for a in labels)
    return SemilatticeGroups(table), indices


def direct_polys(terms, coefficients):
    answer = []
    for row in coefficients:
        result = Counter()
        for a, c in zip(terms, row):
            result[a] += c
        answer.append(dict(result))
    return tuple(answer)


def regular(table, polynomial):
    """Signed left-regular matrix from the literal input table."""
    n = len(table)
    columns = []
    for values in zip(*table):
        image = [0] * n
        for a, c in polynomial.items():
            image[values[a]] += c
        columns.append(image)
    return sp.Matrix(columns).T


def direct_vector(table, value):
    return sp.Matrix([value.get(a, 0) for a in range(len(table))])


def direct_scalar(table, rows, q):
    n = len(table)
    equations = sp.zeros(0, n)
    for row in rows:
        equations = equations.col_join(regular(table, row))
    reading = regular(table, q)
    return any(any(reading * witness) for witness in equations.nullspace())


def replay(monoid, terms, rows, q, result):
    table = monoid.table
    direct = direct_polys(terms, rows)
    expected = direct_scalar(table, direct, q)
    assert (result is not None) == expected
    if result is None:
        return
    cert = result.certificate
    assert verify_packet(monoid, terms, rows, q, cert)
    assert all(type(n) is int for n in result.witness.values())
    assert 0 < sum(map(abs, result.witness.values())) <= cert.bound
    vector = direct_vector(table, result.witness)
    assert all(not any(regular(table, p) * vector) for p in direct)
    assert any(regular(table, q) * vector)
    assert trace_projection(monoid, terms, cert, q) == (result.witness, result.trace_shift)


def check_failed_common_evaluation():
    m, idx = meet_product((1, 1), scramble=True)
    a, b, zero = (idx[0, None], idx[None, 0], idx[None, None])
    q = {a: 1, b: 1, zero: -1}
    terms = a, b
    rows = ((1, 0), (0, 1))
    # b-zero survives at the b-face, and a-zero at the a-face.
    assert verify_packet(m, (a,), ((1,),), q, PacketCertificate(1, (), (None,), {0: (b, zero)}, m.one))
    assert verify_packet(m, (b,), ((1,),), q, PacketCertificate(1, (), (None,), {0: (a, zero)}, m.one))
    cert = PacketCertificate(1, (), (None, None), {0: (b, zero), 1: (a, zero)}, m.one)
    assert not verify_packet(m, terms, rows, q, cert)
    assert packet_test(m, terms, rows, q) is None
    assert direct_scalar(m.table, ({a: 1},), q) and direct_scalar(m.table, ({b: 1},), q)
    assert not direct_scalar(m.table, ({a: 1}, {b: 1}), q)
    group, values = meet_product((2,))
    terms = values[0,], values[1,]
    assert packet_test(group, terms, ((1, 1),)) is not None
    assert packet_test(group, terms, ((1, -1),)) is not None
    assert packet_test(group, terms, ((1, 1), (1, -1))) is None
    print("Common reading: both outside collisions are individually available, but their product vanishes and the simultaneous test rejects")


def check_multiple_packets():
    m, idx = meet_product((6, 1, 1), scramble=True)
    terms = tuple(idx[j, 0, 0] for j in (0, 2, 4, 0, 3)) + (idx[1, None, 0], idx[5, None, 0])
    rows = ((1, 1, 1, 0, 0, 3, -3), (0, 0, 0, 1, 1, -2, 2))
    q = {idx[0, 0, None]: 1, idx[0, None, None]: -1}
    answer = packet_test(m, terms, rows, q, b=12, split_packets=True)
    replay(m, terms, rows, q, answer)
    assert answer is not None and answer.certificate.face == idx[0, 0, None]
    assert sorted(map(len, answer.certificate.packets)) == [2, 3]
    assert set(answer.certificate.outside_pairs) == {5, 6}
    assert {answer.certificate.phases[i] for i in (0, 1, 2)} == {0, 4, 8}
    assert {answer.certificate.phases[i] for i in (3, 4)} == {0, 6}
    assert all(len(tuple(m.local_characters(e))) == len(m.groups[e]) for e in m.idempotents)
    single = packet_test(m, terms, rows, q, b=6)
    replay(m, terms, rows, q, single)
    assert tuple(map(len, single.certificate.packets)) == (5,)
    print("Weighted packets: one face supports simultaneous three-root and two-root packets and two outside pairs; traces keep the signed reading")


def check_relative_and_empty():
    m, idx = meet_product((12,), scramble=True)
    terms = idx[0,], idx[3,]
    rows = ((1, -1),)
    assert m.relative_exponent(terms) == 4 and m.exponent == 12
    q = {idx[0,]: 1}
    answer = packet_test(m, terms, rows, q, b=4)
    replay(m, terms, rows, q, answer)
    try:
        packet_test(m, terms, rows, q, b=2)
    except ValueError as exc:
        assert "relative torsion exponent 4" in str(exc)
    else:
        raise AssertionError("invalid common relative exponent accepted")
    for test_rows in ((), ((),), ((), ())):
        answer = packet_test(m, (), test_rows, q)
        replay(m, (), test_rows, q, answer)
        assert answer.witness == {m.one: 1}
    assert packet_test(m, (), (), {}) is None
    try:
        SemilatticeGroups(((0, 1, 2), (1, 2, 2), (2, 2, 2)))
    except ValueError as exc:
        assert "local group" in str(exc)
    else:
        raise AssertionError("a nilpotent nongroup component was accepted")
    print("Relative exponent: order four works inside exponent twelve; invalid exponent, empty signs, and a non-Clifford table checked")


def check_linking_map():
    labels = tuple((level, j) for level, n in enumerate((3, 6)) for j in range(n))
    indices = {a: i for i, a in enumerate(labels)}

    def multiply(a, b):
        level = min(a[0], b[0])
        return indices[level, (a[1] + b[1]) % (3, 6)[level]]

    monoid = SemilatticeGroups(tuple(tuple(multiply(a, b) for b in labels) for a in labels))
    assert monoid.face_exponents == {indices[0, 0]: 3, indices[1, 0]: 6}
    terms = tuple(indices[1, j] for j in range(3))
    rows = ((1, 1, 1),)
    q = {indices[0, 0]: 1}
    answer = packet_test(monoid, terms, rows, q)
    replay(monoid, terms, rows, q, answer)
    assert answer.certificate.face == indices[0, 0]
    assert set(answer.certificate.phases) == {0, 2, 4}
    print("Nontrivial linking map: C6 projects onto C3 at the detecting face and gives the expected third-root packet")


def check_random_scalars():
    rng = Random(53159)
    positives = 0
    for moduli in ((1,), (2,), (3,), (2, 2), (2, 3)):
        monoid, _ = meet_product(moduli, scramble=True)
        for draws in range(21):
            terms = tuple(rng.choice(monoid.elements) for _ in range(rng.randrange(1, 7)))
            rows = tuple(tuple(Fraction(rng.randrange(-2, 3), rng.randrange(1, 4)) for _ in terms)
                         for _ in range(draws % 4))
            q = {rng.choice(monoid.elements): Fraction(rng.choice((-2, -1, 1, 2)), 2) for _ in range(4)}
            answer = packet_test(monoid, terms, rows, q, split_packets=True)
            replay(monoid, terms, rows, q, answer)
            positives += answer is not None
    print(f"Signed regular oracle: 105 scalar systems match direct nullspaces, including {positives} integral witnesses")


def matrix_operator(table, rows):
    return sp.BlockMatrix([[regular(table, p) for p in row] for row in rows]).as_explicit()


def check_matrices():
    rng = Random(13891)
    monoid, _ = meet_product((2, 1), scramble=True)
    positives = 0
    for n, h in product(range(1, 4), range(3)):
        for _ in range(3):
            def polynomial():
                return {rng.choice(monoid.elements): Fraction(rng.randrange(-2, 3), rng.randrange(1, 4))
                        for _ in range(2)}
            matrix = tuple(tuple(polynomial() for _ in range(n)) for _ in range(h))
            q = tuple(polynomial() for _ in range(n))
            rows = matrix_operator(monoid.table, matrix) if matrix else sp.zeros(0, n * len(monoid.elements))
            target = matrix_operator(monoid.table, (q,))
            expected = any(any(target * x) for x in rows.nullspace())
            witness = matrix_packet_test(monoid, matrix, q)
            assert (witness is not None) == expected
            if witness is not None:
                flat = sp.Matrix([x.get(a, 0) for x in witness.column for a in monoid.elements])
                assert not any(rows * flat) and any(target * flat)
                assert all(type(c) is int for x in witness.column for c in x.values())
                positives += 1
    print(f"Minor and cofactor replay: 27 matrix tests match block-regular nullspaces, including {positives} integral columns")


if __name__ == "__main__":
    check_failed_common_evaluation()
    check_multiple_packets()
    check_relative_and_empty()
    check_linking_map()
    check_random_scalars()
    check_matrices()
