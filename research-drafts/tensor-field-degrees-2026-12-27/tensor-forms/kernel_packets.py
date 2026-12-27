"""Exact vanishing-packet kernels in finite commutative semilattices of groups.

The input monoid is a multiplication table on 0,...,n-1. The element
index denoting its identity is inferred. Polynomials are sparse maps
from monoid elements to rational coefficients. A packet certificate
also records an evaluation common to all its factors.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, lcm

import sympy as sp


def _rational(value):
    if isinstance(value, (int, Fraction, sp.Rational)):
        return Fraction(value)
    raise ValueError("coefficients must be exact rational numbers")


def _clean(poly):
    return {key: value for key, value in poly.items() if value}


class SemilatticeGroups:
    """Validate and decompose a finite commutative monoid into local groups."""

    def __init__(self, multiplication):
        self.table = tuple(tuple(row) for row in multiplication)
        self.elements = tuple(range(len(self.table)))
        if not self.elements or any(len(row) != len(self.elements) or
                                    any(type(x) is not int or x not in self.elements for x in row)
                                    for row in self.table):
            raise ValueError("a finite square multiplication table is required")
        self.one = next((i for i in self.elements if self.table[i] == self.elements), None)
        if self.one is None or any(self.mul(a, b) != self.mul(b, a) for a, b in product(self.elements, repeat=2)):
            raise ValueError("a commutative monoid with identity is required")
        if any(self.mul(self.mul(a, b), c) != self.mul(a, self.mul(b, c))
               for a, b, c in product(self.elements, repeat=3)):
            raise ValueError("multiplication is not associative")
        self.idempotents = tuple(a for a in self.elements if self.mul(a, a) == a)
        local, order = [], []
        for a in self.elements:
            power = a
            for n in range(1, len(self.elements) + 1):
                if self.mul(power, power) == power:
                    if self.mul(power, a) != a:
                        raise ValueError("every element must belong to a local group")
                    local.append(power)
                    order.append(n)
                    break
                power = self.mul(power, a)
            else:
                raise ValueError("no idempotent power found")
        self.local = tuple(local)
        self.order = tuple(order)
        self.exponent = lcm(*order)
        self.groups = {e: tuple(a for a in self.elements if self.local[a] == e) for e in self.idempotents}
        self.face_exponents = {e: lcm(*(self.order[a] for a in group)) for e, group in self.groups.items()}

    def mul(self, a, b):
        return self.table[a][b]

    def power(self, a, n):
        if type(n) is not int or n < 0:
            raise ValueError("monoid powers require a nonnegative integer")
        result = self.one
        while n:
            if n % 2:
                result = self.mul(result, a)
            a = self.mul(a, a)
            n //= 2
        return result

    def visible(self, element, face):
        return self.mul(face, self.local[element]) == face

    def relative_exponent(self, terms):
        result = 1
        for e in self.idempotents:
            survivors = tuple(dict.fromkeys(self.mul(e, a) for a in terms if self.visible(a, e)))
            if survivors:
                root = survivors[0]
                inverse = self.power(root, self.order[root] - 1) if self.order[root] > 1 else e
                for a in survivors[1:]:
                    result = lcm(result, self.order[self.mul(a, inverse)])
        return result

    def local_characters(self, face):
        """Character exponents modulo this face's exponent, in local group order."""
        group = self.groups[face]
        subgroup = {face}
        partial = [{face: 0}]
        m = self.face_exponents[face]
        for g in group:
            if g in subgroup:
                continue
            reps = [face]
            power = g
            while power not in subgroup:
                reps.append(power)
                power = self.mul(power, g)
            old = tuple(sorted(subgroup))
            step = len(reps)
            divisor = gcd(step, m)
            reduced = m // divisor
            updated = []
            for row in partial:
                if row[power] % divisor:
                    continue
                base = (row[power] // divisor) * pow(step // divisor, -1, reduced) % reduced if reduced > 1 else 0
                for value in range(base, m, reduced):
                    updated.append({self.mul(h, a): (row[a] + i * value) % m
                                    for i, h in enumerate(reps) for a in old})
            partial = updated
            subgroup = set(partial[0])
        for values in partial:
            yield tuple(values[g] for g in group)

    def polynomial(self, value):
        result = {}
        for element, coeff in value.items():
            if type(element) is not int or element not in self.elements:
                raise ValueError("unknown monoid element")
            result[element] = _rational(coeff)
        return _clean(result)

    def multiply(self, p, q):
        output = Counter()
        for (a, x), (b, y) in product(p.items(), q.items()):
            output[self.mul(a, b)] += x * y
        return _clean(output)

    def row_polynomials(self, terms, coefficients):
        polys = []
        for row in coefficients:
            p = Counter()
            for a, c in zip(terms, row):
                p[a] += c
            polys.append(_clean(p))
        return tuple(polys)


@cache
def _roots(modulus):
    field = sp.QQ if modulus <= 2 else sp.QQ.cyclotomic_field(modulus)
    generator = field.one if modulus == 1 else (-field.one if modulus == 2 else field.unit)
    return field, tuple(generator**n for n in range(modulus))


def _arguments(monoid, terms, coefficients, q, b):
    terms = tuple(terms)
    if any(type(a) is not int or a not in monoid.elements for a in terms):
        raise ValueError("unknown monoid element in terms")
    rows = tuple(tuple(map(_rational, row)) for row in coefficients)
    if any(len(row) != len(terms) for row in rows):
        raise ValueError("each signed sum needs one coefficient per listed term")
    q = {monoid.one: Fraction(1)} if q is None else monoid.polynomial(q)
    if type(b) is not int and b is not None:
        raise ValueError("the relative exponent must be a positive integer")
    exponent = monoid.relative_exponent(terms)
    if b is None:
        b = exponent
    if b < 1 or b % exponent:
        raise ValueError(f"b must be a positive multiple of relative torsion exponent {exponent}")
    return terms, rows, q, b


@dataclass(frozen=True)
class PacketCertificate:
    b: int
    packets: tuple
    phases: tuple
    outside_pairs: dict
    stabilizer: int
    face: int | None = None
    character: tuple | None = None

    @property
    def bound(self):
        r = len(self.phases)
        outside = len(self.outside_pairs)
        return int(sp.totient(self.b)) * 2**outside * self.b**(r - outside - len(self.packets))


@dataclass(frozen=True)
class PacketResult:
    certificate: PacketCertificate
    witness: dict
    trace_shift: int


def _evaluate(polynomial, exponents, field, roots):
    return sum((field.convert(c) * roots[exponents[a]]
                for a, c in polynomial.items() if exponents[a] is not None), field.zero)


def _partition(survivors, phases, rows, b, split_packets):
    field, roots = _roots(b)

    def vanishes(packet):
        return all(sum((field.convert(row[i]) * roots[phases[i]] for i in packet), field.zero) == field.zero
                   for row in rows)

    if not survivors:
        return ()
    if not split_packets:
        return (survivors,)
    rest = survivors
    packets = []
    while rest:
        packet = next(candidate for size in range(1, len(rest) + 1)
                      for candidate in combinations(rest, size) if vanishes(candidate))
        packets.append(packet)
        rest = tuple(i for i in rest if i not in packet)
    return tuple(packets)


def _certificate(monoid, terms, rows, q, b, split_packets):
    polys = monoid.row_polynomials(terms, rows)
    for e in monoid.idempotents:
        m = monoid.face_exponents[e]
        field, roots = _roots(m)
        for values in monoid.local_characters(e):
            char = dict(zip(monoid.groups[e], values))
            exponents = tuple(char[monoid.mul(e, a)] if monoid.visible(a, e) else None for a in monoid.elements)
            if not _evaluate(q, exponents, field, roots):
                continue
            if any(_evaluate(p, exponents, field, roots) for p in polys):
                continue
            survivors = tuple(i for i, a in enumerate(terms) if exponents[a] is not None)
            phases = [None] * len(terms)
            if survivors:
                root = exponents[terms[survivors[0]]]
                for i in survivors:
                    delta = (exponents[terms[i]] - root) % m
                    phase, remainder = divmod(delta * b, m)
                    if remainder:
                        raise AssertionError("relative exponent did not kill a ratio")
                    phases[i] = phase
            packets = _partition(survivors, phases, rows, b, split_packets)
            for packet in packets:
                leader = phases[packet[0]]
                for i in packet:
                    phases[i] = (phases[i] - leader) % b
            outside = {i: (monoid.one, monoid.local[a]) for i, a in enumerate(terms) if phases[i] is None}
            return PacketCertificate(b, packets, tuple(phases), outside, e if survivors else monoid.one, e, values)
    return None


def _phase_multiply(monoid, left, right, modulus):
    result = Counter()
    for ((a, h), c), ((b, k), d) in product(left.items(), right.items()):
        result[monoid.mul(a, b), (h + k) % modulus] += c * d
    return _clean(result)


def packet_product(monoid, terms, certificate):
    """Expand Z as {(monoid_element, root_exponent): integer}."""
    b = certificate.b
    w = certificate.stabilizer
    for packet in certificate.packets:
        for i in packet:
            w = monoid.mul(w, terms[i])
    result = {(w, 0): 1}
    for u, v in certificate.outside_pairs.values():
        if u == v:
            return {}
        result = _phase_multiply(monoid, result, {(u, 0): 1, (v, 0): -1}, b)
    for packet in certificate.packets:
        a = terms[packet[0]]
        for i in packet[1:]:
            raw = Counter()
            for h in range(b):
                raw[monoid.mul(monoid.power(terms[i], h), monoid.power(a, b - 1 - h)),
                    -h * certificate.phases[i] % b] += 1
            result = _phase_multiply(monoid, result, raw, b)
    return result


def _check_shape(monoid, terms, rows, cert):
    b = cert.b
    if (len(cert.phases) != len(terms) or type(cert.stabilizer) is not int or cert.stabilizer not in monoid.elements
            or any(not packet for packet in cert.packets)):
        return False
    inside = tuple(i for packet in cert.packets for i in packet)
    indices = (*inside, *cert.outside_pairs)
    if (any(type(i) is not int for i in indices) or len(indices) != len(terms)
            or set(indices) != set(range(len(terms)))):
        return False
    for i, (u, v) in cert.outside_pairs.items():
        if (u not in monoid.elements or v not in monoid.elements or cert.phases[i] is not None
                or monoid.mul(terms[i], u) != monoid.mul(terms[i], v)):
            return False
    if any(type(cert.phases[i]) is not int or not 0 <= cert.phases[i] < b for i in inside):
        return False
    field, roots = _roots(b)
    for packet in cert.packets:
        leader = packet[0]
        if cert.phases[leader] != 0:
            return False
        power = monoid.mul(cert.stabilizer, monoid.power(terms[leader], b))
        if any(monoid.mul(cert.stabilizer, monoid.power(terms[i], b)) != power for i in packet):
            return False
        if any(sum((field.convert(row[i]) * roots[cert.phases[i]] for i in packet), field.zero) for row in rows):
            return False
    return True


def _evaluate_z(raw, b):
    field, roots = _roots(b)
    output = {}
    for (a, h), c in raw.items():
        output[a] = output.get(a, field.zero) + field.convert(c) * roots[h]
    return _clean(output)


def verify_packet(monoid, terms, coefficients, q, certificate):
    """Verify the packet equations and the exact common nonvanishing qZ."""
    terms, rows, q, b = _arguments(monoid, terms, coefficients, q, certificate.b)
    if not _check_shape(monoid, terms, rows, certificate):
        return False
    z = packet_product(monoid, terms, certificate)
    return bool(_evaluate_z(_phase_multiply(monoid, z, {(a, 0): c for a, c in q.items()}, b), b))


@cache
def _root_trace(b, h):
    # Ramanujan sum: the field trace of the h-th power of the primitive root.
    return sum(int(d * sp.mobius(b // d)) for d in sp.divisors(gcd(b, h)))


def trace_projection(monoid, terms, certificate, q=None):
    """Return an integral trace of zeta**u Z preserving q-nonvanishing."""
    q = {monoid.one: Fraction(1)} if q is None else monoid.polynomial(q)
    z = packet_product(monoid, tuple(terms), certificate)
    b = certificate.b
    traces = tuple(_root_trace(b, h) for h in range(b))
    for shift in range(b):
        vector = Counter()
        for (a, h), c in z.items():
            vector[a] += traces[(h + shift) % b] * c
        witness = _clean(vector)
        if monoid.multiply(q, witness):
            return witness, shift
    raise ValueError("qZ is zero; no trace can preserve its nonvanishing")


def packet_test(monoid, terms, coefficients, q=None, *, b=None, split_packets=False):
    """Find a packet certificate and an integral kernel witness, or return None.

    b defaults to the common relative exponent of the listed terms.
    split_packets refines the surviving list into simultaneous vanishing
    subpackets. Leaving it off avoids a subset enumeration.
    """
    terms, rows, q, b = _arguments(monoid, terms, coefficients, q, b)
    cert = _certificate(monoid, terms, rows, q, b, split_packets)
    if cert is None:
        return None
    witness, shift = trace_projection(monoid, terms, cert, q)
    return PacketResult(cert, witness, shift)


def _determinant(monoid, rows):
    n = len(rows)
    determinant = Counter()
    for permutation in permutations(range(n)):
        sign = (-1)**sum(permutation[i] > permutation[j] for i, j in combinations(range(n), 2))
        term = {monoid.one: sign}
        for i, j in enumerate(permutation):
            term = monoid.multiply(term, rows[i][j])
            if not term:
                break
        determinant.update(term)
    return _clean(determinant)


@dataclass(frozen=True)
class MatrixWitness:
    rows: tuple
    columns: tuple
    packet: PacketResult
    column: tuple


def matrix_packet_test(monoid, matrix, conclusion):
    """Implement the scalar minor tests and integral cofactor witness of bk:minors."""
    conclusion = tuple(monoid.polynomial(p) for p in conclusion)
    matrix = tuple(tuple(monoid.polynomial(p) for p in row) for row in matrix)
    h, n = len(matrix), len(conclusion)
    if any(len(row) != n for row in matrix):
        raise ValueError("matrix rows and the conclusion must have the same width")
    for r in range(min(h, n - 1) + 1):
        minors = [_determinant(monoid, tuple(tuple(matrix[i][j] for j in js) for i in rows))
                  for rows in combinations(range(h), r + 1) for js in combinations(range(n), r + 1)]
        terms = tuple(dict.fromkeys(a for p in minors for a in p))
        coefficients = tuple(tuple(p.get(a, 0) for a in terms) for p in minors)
        for rows, columns in product(combinations(range(h), r), combinations(range(n), r + 1)):
            chosen = tuple(tuple(matrix[i][j] for j in columns) for i in rows)
            d = _determinant(monoid, (*chosen, tuple(conclusion[j] for j in columns)))
            if not d:
                continue
            scalar = packet_test(monoid, terms, coefficients, d)
            if scalar is None:
                continue
            column = [{} for _ in range(n)]
            for pos, j in enumerate(columns):
                submatrix = tuple((*row[:pos], *row[pos + 1:]) for row in chosen)
                sign = (-1)**(r + pos)
                cofactor = _determinant(monoid, submatrix)
                column[j] = {a: sign * c for a, c in monoid.multiply(cofactor, scalar.witness).items()}
            scale = lcm(*(Fraction(c).denominator for p in column for c in p.values()))
            integral = tuple({a: int(c * scale) for a, c in p.items()} for p in column)
            return MatrixWitness(rows, columns, scalar, integral)
    return None
