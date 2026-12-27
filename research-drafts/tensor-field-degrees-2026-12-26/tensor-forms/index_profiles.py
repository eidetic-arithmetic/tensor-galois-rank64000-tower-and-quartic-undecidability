"""Exact profile tests and arithmetic bounds for connected-profiles.tex.

Local fields are supplied as factor degrees and ordered relative-degree
GCDs r(V, W). The module does not enumerate or construct local fields.
For a place, target divisibility rows follow the original generator lists
in order, followed by the auxiliary weights. The common coefficients are
shared by every place. Candidate lists may have different total degrees.
"""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from math import gcd, prod

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def _factor(n):
    return {int(p): int(a) for p, a in sp.factorint(n).items()}


def _divisors(n):
    return tuple(map(int, sp.divisors(n)))


def valuation(n, prime, cap=None):
    """Return the prime valuation, optionally truncated at cap."""
    if not n:
        if cap is None:
            raise ValueError("zero needs a truncation bound")
        return cap
    if prime < 2:
        raise ValueError("the valuation base must be at least two")
    answer = 0
    while n % prime == 0 and (cap is None or answer < cap):
        n //= prime
        answer += 1
    return answer


def index_modulus(index, max_excluded):
    """Compute P from the index and the largest excluded degree in §6."""
    if index <= 1 or max_excluded <= 0:
        raise ValueError("index greater than one and a positive excluded degree are required")
    modulus = 1
    for p, a in _factor(index).items():
        bound = max_excluded
        while bound >= p:
            a += 1
            bound //= p
        modulus *= p**a
    return modulus


def permitted_weight(weight, subgroup_index, modulus, residue_characteristic, index_p_subgroups):
    """Apply the supplied local index counts from the permitted-weight lemma."""
    if subgroup_index <= 0 or modulus <= 1:
        raise ValueError("positive subgroup index and nontrivial modulus required")
    for p, cap in _factor(modulus).items():
        minimum = valuation(subgroup_index, p, cap)
        actual = valuation(weight, p, cap)
        forbidden = p != residue_characteristic and index_p_subgroups.get(p, 0) == p + 1
        if actual < minimum or forbidden and actual != minimum:
            return False
    return True


def _crt(residues):
    residues = tuple(residues)
    modulus = prod(m for _, m in residues)
    return sum(r * (modulus // m) * pow(modulus // m, -1, m) for r, m in residues) % modulus


def compress_weights(weights, modulus):
    """Replace one nonempty class of auxiliary rows by at most three weights."""
    weights = tuple(weights)
    if not weights or modulus <= 1:
        raise ValueError("a nonempty weight class and nontrivial modulus are required")
    total = sum(weights)
    factors = _factor(modulus)
    minimum = {p: min(valuation(w, p, cap) for w in weights) for p, cap in factors.items()}
    use_three = 2 in factors and minimum[2] < factors[2] and (total // (2**minimum[2])) % 2 == 1
    count = 3 if use_three else 2
    local = [[] for _ in range(count)]
    for p, cap in factors.items():
        s = minimum[p]
        if s == cap:
            units = [0] * count
        else:
            value = total // (p**s)
            extra = [1] if use_three else []
            remainder = value - sum(extra)
            first = next(i for i in range(1, p) if (remainder - i) % p)
            units = [first, remainder - first, *extra]
        for rows, unit in zip(local, units):
            rows.append((unit * p**s, p**cap))
    return tuple(_crt(rows) for rows in local)


def solve_congruences(matrix, rhs, modulus):
    """Solve A x = rhs modulo modulus, returning one residue vector or None."""
    a = sp.Matrix(matrix)
    b = sp.Matrix(a.rows, 1, tuple(rhs))
    if modulus <= 1 or b.shape != (a.rows, 1) or any(not x.is_Integer for x in [*a, *b]):
        raise ValueError("an integer matrix, matching right-hand side and modulus greater than one are required")
    if not a.rows or not a.cols:
        return (0,) * a.cols if all(int(x) % modulus == 0 for x in b) else None
    diagonal, left, right = smith_normal_decomp(DomainMatrix.from_Matrix(a).convert_to(sp.ZZ))
    d, transformed, right = diagonal.to_Matrix(), left.to_Matrix() * b, right.to_Matrix()
    coordinates = sp.zeros(a.cols, 1)
    for i, value in enumerate(transformed):
        c = int(value) % modulus
        diagonal_entry = int(d[i, i]) if i < d.cols else 0
        divisor = gcd(diagonal_entry, modulus)
        if c % divisor:
            return None
        reduced_modulus = modulus // divisor
        if reduced_modulus > 1:
            coordinates[i] = (c // divisor) * pow(diagonal_entry // divisor, -1, reduced_modulus) % reduced_modulus
    return tuple(int(x) % modulus for x in right * coordinates)


@dataclass(frozen=True)
class TargetList:
    degrees: tuple
    divisibilities: tuple
    name: str = ""


@dataclass(frozen=True)
class PlaceProfile:
    generator_factors: tuple
    auxiliary_weights: tuple
    candidates: tuple


@dataclass(frozen=True)
class ProfileSolution:
    coefficients: tuple
    auxiliary_coefficient: int
    targets: tuple
    entries: tuple


def _profile_rows(degrees, place):
    if len(place.generator_factors) != len(degrees) or not place.auxiliary_weights:
        raise ValueError("each place needs all generator lists and a nonempty auxiliary list")
    result = []
    for i, factors in enumerate(place.generator_factors):
        if sum(factors) != degrees[i] or any(x <= 0 for x in factors):
            raise ValueError("local generator factors must have the specified total degree")
        result.extend((i, x) for x in factors)
    result.extend((len(degrees), x) for x in place.auxiliary_weights)
    return tuple(result)


def _check_target(target, rows, known):
    if not target.degrees or any(w <= 0 for w in target.degrees) or len(target.divisibilities) != len(rows):
        raise ValueError("target lists need positive field degrees and one divisibility row per input factor")
    for (i, weight), divisibilities in zip(rows, target.divisibilities):
        if len(divisibilities) != len(target.degrees):
            raise ValueError("each divisibility row must use the same target list")
        for w, r in zip(target.degrees, divisibilities):
            if r <= 0 or w % r or (i < known and weight * r % w):
                raise ValueError("invalid ordered relative-degree GCD r(V,W)")


def solve_index_profiles(degrees, index, target_degree, places, *, modulus=None):
    """Find target lists and a shared coefficient vector passing §6, or return None."""
    degrees = tuple(degrees)
    places = tuple(places)
    if not degrees or not places or index <= 1 or target_degree <= 0 or target_degree % index:
        raise ValueError("valid index, positive target multiple, degrees and places are required")
    if any(d <= 0 or d % index for d in degrees):
        raise ValueError("every successful degree must be a positive multiple of the index")
    modulus = index_modulus(index, target_degree) if modulus is None else modulus
    if modulus <= 1:
        raise ValueError("modulus must exceed one")
    profiles = tuple(_profile_rows(degrees, place) for place in places)
    candidates = []
    for place, rows in zip(places, profiles):
        if sum(place.auxiliary_weights) % modulus != index % modulus:
            raise ValueError("auxiliary weights must sum to the index modulo the specified modulus")
        local = tuple(target for target in place.candidates if sum(target.degrees) == target_degree)
        for target in local:
            _check_target(target, rows, len(degrees))
        candidates.append(local)
    for targets in product(*candidates):
        auxiliary = len(degrees)
        width = auxiliary + 1 + sum(len(rows) * len(target.degrees) for rows, target in zip(profiles, targets))
        balance = [d // index for d in degrees] + [1] + [0] * (width - auxiliary - 1)
        matrix, rhs = [balance], [target_degree // index]
        next_column = auxiliary + 1
        local_columns = []
        for rows, target in zip(profiles, targets):
            target_columns = [[0] * width for _ in target.degrees]
            entry_columns = []
            for (i, weight), divisibilities in zip(rows, target.divisibilities):
                row = [0] * width
                row[i] = -1
                columns = []
                for a, divisor in enumerate(divisibilities):
                    row[next_column] = divisor
                    target_columns[a][next_column] = weight * divisor
                    columns.append((next_column, divisor))
                    next_column += 1
                matrix.append(row)
                rhs.append(0)
                entry_columns.append(columns)
            matrix.extend(target_columns)
            rhs.extend(target.degrees)
            local_columns.append(entry_columns)
        solution = solve_congruences(matrix, rhs, modulus)
        if solution is not None:
            entries = tuple(tuple(tuple(solution[c] * divisor % modulus for c, divisor in row)
                                  for row in rows) for rows in local_columns)
            return ProfileSolution(solution[:auxiliary], solution[auxiliary], targets, entries)
    return None


def lift_profile_at_prime(degrees, index, target_degree, places, solution, auxiliary_factors, prime, modulus):
    """Lift a §6 solution to exact p-integral entries for supplied auxiliary fields.

    The common total D of the actual auxiliary fields must satisfy the
    auxiliary-degree congruence. The same ordered GCD rows are used.
    """
    degrees, places = tuple(degrees), tuple(places)
    auxiliary_factors = tuple(tuple(factors) for factors in auxiliary_factors)
    if not sp.isprime(prime) or index % prime or modulus % prime or len(auxiliary_factors) != len(places):
        raise ValueError("lift at a prime dividing the index with actual factors at every place")
    total = sum(auxiliary_factors[0])
    if not total or (total - index) % (index * modulus) or gcd(*degrees, total) != index:
        raise ValueError("the actual auxiliary degree must satisfy the index congruence")
    coefficients = tuple(map(Fraction, solution.coefficients))
    aux = (target_degree - sum(d * t for d, t in zip(degrees, coefficients))) / total
    p_power = prime**valuation(modulus, prime)
    if (aux - solution.auxiliary_coefficient).numerator % p_power or aux.denominator % prime == 0:
        raise ValueError("the auxiliary coefficient does not lift the supplied residue")
    lifted = []
    for place, target, entries, factors in zip(places, solution.targets, solution.entries, auxiliary_factors):
        if (len(factors) != len(place.auxiliary_weights) or sum(factors) != total
                or any(h <= 0 or (h - w) % modulus for h, w in zip(factors, place.auxiliary_weights))):
            raise ValueError("the actual auxiliary fields do not match the prescribed weights")
        known = tuple((i, w) for i, values in enumerate(place.generator_factors) for w in values)
        rows = known + tuple((len(degrees), w) for w in factors)
        values = [list(map(Fraction, row)) for row in entries]
        for (i, _), row in zip(rows, values):
            delta = (*coefficients, aux)[i] - sum(row)
            if delta.numerator % p_power:
                raise ValueError("an original row does not meet its common modular coefficient")
            row[0] += delta
        j = len(known) + min(range(len(factors)), key=lambda i: valuation(factors[i], prime))
        weight = rows[j][1]
        for a, w in enumerate(target.degrees):
            error = sum(h * row[a] for (_, h), row in zip(rows, values)) - w
            values[j][a] -= error / weight
        for (i, _), row, divisibilities in zip(rows, values, target.divisibilities):
            if (sum(row) != (*coefficients, aux)[i]
                    or any((x / r).denominator % prime == 0 for x, r in zip(row, divisibilities))):
                raise ArithmeticError("the modular precision did not preserve the exact local constraints")
        lifted.append(tuple(tuple(row) for row in values))
    return (*coefficients, aux), tuple(lifted)


class NumericalMonoid:
    """Membership and decompositions by shortest paths in the Apéry residues."""

    def __init__(self, generators):
        self.generators = tuple(sorted(set(generators)))
        if not self.generators or self.generators[0] <= 0:
            raise ValueError("nonempty positive monoid generators required")
        self.gcd = gcd(*self.generators)
        scaled = tuple(x // self.gcd for x in self.generators)
        least = scaled[0]
        self.apery = [None] * least
        self.apery[0] = 0
        self._previous = [None] * least
        queue = [(0, 0)]
        while queue:
            distance, residue = heappop(queue)
            if distance != self.apery[residue]:
                continue
            for index, step in enumerate(scaled[1:], 1):
                candidate = distance + step
                other = candidate % least
                if self.apery[other] is None or candidate < self.apery[other]:
                    self.apery[other] = candidate
                    self._previous[other] = (residue, index)
                    heappush(queue, (candidate, other))

    def __contains__(self, n):
        value, remainder = divmod(n, self.gcd)
        return n >= 0 and remainder == 0 and value >= self.apery[value % len(self.apery)]

    def representation(self, n):
        """Return generator multiplicities, or None if the number is missing."""
        if n not in self:
            return None
        value = n // self.gcd
        least = len(self.apery)
        residue = value % least
        counts = [0] * len(self.generators)
        counts[0] = (value - self.apery[residue]) // least
        while residue:
            residue, index = self._previous[residue]
            counts[index] += 1
        return dict(zip(self.generators, counts))

    def gaps(self):
        """Return the gaps inside the nonnegative multiples of the gcd."""
        return tuple(self.gcd * n for n in range(max(self.apery)) if self.gcd * n not in self)


def forced_degree(degree, index):
    """Compute the forced degree of §4 from a single input and the index."""
    if degree <= 0 or index <= 1 or degree % index:
        raise ValueError("positive successful degree divisible by an index greater than one is required")
    result = 1
    for p in _factor(index):
        a = valuation(degree, p)
        m = degree // p**a
        result *= p**max(a * m, a + degree // (2 * p))
    return result


def universal_bounds(degrees, index):
    """Return the lower and upper arithmetic monoids in the universal sandwich."""
    degrees = tuple(degrees)
    if not degrees or index <= 1 or any(d <= 0 or d % index for d in degrees):
        raise ValueError("provide positive degrees divisible by an index greater than one")
    lower = NumericalMonoid((*degrees, forced_degree(degrees[0], index)))
    upper = NumericalMonoid([prod(p**min(valuation(d, p) for d in degrees) for p in _factor(index))])
    return lower, upper


def partition_upper(partition, prime):
    """Return the upper monoid from the independent translation actions on a partition."""
    if not partition or any(h <= 0 for h in partition) or not sp.isprime(prime):
        raise ValueError("a positive partition and a prime are required")
    generators = []
    for h in partition:
        a = valuation(h, prime)
        m = h // prime**a
        generators.extend(u * prime**(a * m // u) for u in _divisors(m))
    return NumericalMonoid(generators)


def cofactor_generators(degree, prime):
    """Return the full prime-power cofactor q -> forced degree (d/q)^q."""
    if degree <= 0 or not sp.isprime(prime) or degree % prime:
        raise ValueError("provide a positive degree divisible by the given prime")
    m = degree // prime**valuation(degree, prime)
    return {p**a: (degree // p**a)**(p**a) for p, a in _factor(m).items()}


def cofactor_crt(degree, prime, exponent):
    """Exact p^exponent membership in the monoid of the cofactor lower bound."""
    generators = cofactor_generators(degree, prime)
    if exponent < valuation(degree, prime):
        return None
    target = prime**exponent
    coefficient_pairs = [(g, (target * pow(g, -1, q)) % q) for q, g in generators.items()]
    remainder = target - sum(g * c for g, c in coefficient_pairs)
    if remainder < 0:
        return None
    coefficient_pairs.append((degree, remainder // degree))
    representation = {}
    for generator, count in coefficient_pairs:
        representation[generator] = representation.get(generator, 0) + count
    return representation


def power_bounds(degree, prime, additional_partitions=()):
    """Return the attainable arithmetic bracket for the least forced exponent."""
    cofactor_generators(degree, prime)
    a = valuation(degree, prime)
    m = degree // prime**a
    partitions = ((degree,), *additional_partitions)
    if any(sum(p) != degree for p in partitions):
        raise ValueError("every partition must have the given total degree")
    upper_monoids = tuple(partition_upper(p, prime) for p in partitions)
    lower_exponent = next(e for e in range(a, a * m + 1) if all(prime**e in upper for upper in upper_monoids))
    upper_exponent = next(e for e in range(a, a * m + 1) if cofactor_crt(degree, prime, e) is not None)
    return lower_exponent, upper_exponent


@dataclass(frozen=True)
class CofactorPlan:
    degree: int
    target: int
    subset_orbit: int | None
    subset_repeats: int
    subset_rows: int
    modulus_part: int
    residual: int
    identity_repeats: tuple
    correction_orbit: int | None
    corrections: tuple


def cofactor_plan(degree, prime, cofactor, partition):
    """Make the compressed incidence and correction plan in §8."""
    if cofactor not in cofactor_generators(degree, prime) or sum(partition) != degree or any(h <= 0 for h in partition):
        raise ValueError("use a full prime-power cofactor and a positive partition of the input degree")
    target = (degree // cofactor)**cofactor
    if len(partition) == 1:
        return CofactorPlan(degree, target, 0, 1, target, cofactor, 0, (0,), None, ())
    ell = next(iter(_factor(cofactor)))
    common = gcd(*partition)
    r = ell**valuation(common, ell)
    w = common // r
    sizes = tuple(h // common for h in partition)
    if r > 1:
        x, i = min((z, i) for i, z in enumerate(sizes) if z % ell)
        width = (w * x)**r
        repeats = target * pow(width, -1, r) % r
    else:
        i, width, repeats = None, 0, 0
    subset_rows = repeats * width
    residual, remainder = divmod(target - subset_rows, r * w**2)
    if remainder or residual < min(sizes) * max(sizes):
        raise ArithmeticError("the numerical margin estimate failed")
    j = next(i for i, z in enumerate(sizes) if z % prime)
    representation = NumericalMonoid(sizes).representation(residual - sizes[j])
    if representation is None:
        raise ArithmeticError("failed to fill the residual rows")
    copies = [0] * len(partition)
    copies[j] = w
    for size, count in representation.items():
        copies[sizes.index(size)] += count * w
    columns = list(map(Fraction, copies))
    if i is not None:
        columns[i] += Fraction(subset_rows, partition[i])
    corrections = tuple((Fraction(target, degree) - c) / partition[j] for c in columns)
    return CofactorPlan(degree, target, i, repeats, subset_rows, r, residual, tuple(copies), j, corrections)
