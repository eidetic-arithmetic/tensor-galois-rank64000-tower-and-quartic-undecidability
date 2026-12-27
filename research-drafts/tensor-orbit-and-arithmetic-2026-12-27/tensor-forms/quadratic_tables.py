"""Exact inverse tests for periodic comparison tables over one ground field.

Tables prescribe either comparisons at each common argument or all
comparisons between argument residue classes. The inverse returns
coefficient tables in finite abelian groups and parity labels.
"""

from dataclasses import dataclass
from itertools import combinations, product
from math import gcd, lcm

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def basis_terms(rank, degree):
    if type(rank) is not int or rank < 0 or degree not in (1, 2):
        raise ValueError("use a nonnegative argument count and degree one or two")
    return (("constant",), *(("linear", i) for i in range(rank)),
            *(("diagonal", i) for i in range(rank) if degree == 2),
            *(("mixed", i, j) for i, j in combinations(range(rank), 2) if degree == 2))


def binomial_vector(argument, degree):
    n = tuple(argument)
    if any(type(x) is not int for x in n) or degree not in (1, 2):
        raise ValueError("provide integer arguments of degree one or two")
    return (1, *n, *(x * (x - 1) // 2 for x in n if degree == 2),
            *(x * y for x, y in combinations(n, 2) if degree == 2))


def simplex_points(rank, degree):
    """All Newton stencil points of total degree <= degree."""
    if not rank:
        yield ()
        return
    for a in range(degree + 1):
        for z in simplex_points(rank - 1, degree - a):
            yield a, *z


def period_bound(exponent, degree):
    if type(exponent) is not int or exponent < 1 or degree not in (1, 2):
        raise ValueError("positive exponent and degree one or two required")
    return exponent * (2 if degree == 2 and exponent % 2 == 0 else 1)


class _Components:
    def __init__(self, members):
        self.parent = dict.fromkeys(members)
        for member in self.parent:
            self.parent[member] = member

    def root(self, item):
        start = item
        while self.parent[item] != item:
            item = self.parent[item]
        while self.parent[start] != item:
            old = self.parent[start]
            self.parent[start] = item
            start = old
        return item

    def join(self, a, b):
        self.parent[self.root(b)] = self.root(a)

    def classes(self):
        result = {}
        for x in self.parent:
            result.setdefault(self.root(x), []).append(x)
        return tuple(tuple(xs) for xs in result.values())


def _classes(keys, color):
    sets = {}
    for k in keys:
        sets.setdefault(color(k), []).append(k)
    return tuple(tuple(values) for values in sets.values())


def _residues(period, rank):
    return tuple(product(range(period), repeat=rank))


def _parities(residue, period):
    return (tuple(x % 2 for x in residue),) if period % 2 == 0 else _residues(2, len(residue))


def _difference(x, y):
    result = dict(x)
    for j, value in y.items():
        result[j] = result.get(j, 0) - value
    return {j: v for j, v in result.items() if v}


def _smith(generators, width):
    """Return Smith diagonal and the left map on the ambient lattice."""
    if not width:
        return (), ()
    columns = tuple(x for x in generators if x)
    if not columns:
        return (0,) * width, tuple(tuple(int(i == j) for j in range(width)) for i in range(width))
    entries = {}
    for j, column in enumerate(columns):
        for i, value in column.items():
            entries.setdefault(i, {})[j] = sp.ZZ(value)
    relation = DomainMatrix(entries, (width, len(columns)), sp.ZZ)
    # Compress the column lattice before forming a Smith change of basis.
    basis = hermite_normal_form(relation.to_Matrix())
    relation = DomainMatrix.from_Matrix(basis).convert_to(sp.ZZ)
    diagonal, left, _ = (m.to_Matrix() for m in smith_normal_decomp(relation))
    orders = tuple(abs(int(diagonal[i, i])) if i < diagonal.cols else 0 for i in range(width))
    return orders, tuple(tuple(map(int, left.row(i))) for i in range(width))


def _value(row, sparse):
    return sum(row[j] * value for j, value in sparse.items())


def _finite_coordinates(generators, width, observed=()):
    orders, rows = _smith(generators, width)
    result = []
    for order, row in zip(orders, rows):
        if order == 1:
            continue
        if order == 0:
            values = tuple(_value(row, x) for x in observed)
            if not values:
                raise ArithmeticError("the same-argument difference lattice should be full rank")
            order = max(values) - min(values) + 1
        if order > 1:
            result.append((order, row))
    return tuple(result)


@dataclass(frozen=True)
class Family:
    """Formal inverse in a finite coefficient group, plus real parity labels."""

    rank: int
    degree: int
    orders: tuple
    coefficients: dict
    labels: dict

    @property
    def exponent(self):
        return lcm(*self.orders)

    @property
    def period(self):
        return lcm(2 if self.labels else 1, period_bound(self.exponent, self.degree))

    def normalize(self, values):
        return tuple(x % m for x, m in zip(values, self.orders, strict=True))

    def arithmetic(self, obj, argument):
        u = binomial_vector(argument, self.degree)
        coefficients = self.coefficients[obj]
        if len(u) != len(coefficients):
            raise ValueError("incorrect argument dimension")
        result = (sum(a * vector[j] for a, vector in zip(u, coefficients)) for j in range(len(self.orders)))
        return self.normalize(result)

    def label(self, obj, argument):
        if not self.labels:
            return 0
        return self.labels[obj, tuple(x % 2 for x in argument)]

    def equal(self, i, n, j, m=None):
        n = tuple(n)
        m = n if m is None else tuple(m)
        return self.arithmetic(i, n) == self.arithmetic(j, m) and self.label(i, n) == self.label(j, m)

    def polar(self, obj, n, m):
        n, m = tuple(n), tuple(m)
        origin = self.arithmetic(obj, (0,) * self.rank)
        a, b = self.arithmetic(obj, n), self.arithmetic(obj, m)
        summed = self.arithmetic(obj, tuple(x + y for x, y in zip(n, m, strict=True)))
        return self.normalize(x - y - z + w for x, y, z, w in zip(summed, a, b, origin))


@dataclass(frozen=True)
class ForcedPair:
    first: tuple
    second: tuple
    arithmetic: tuple
    label: int


@dataclass(frozen=True)
class Decision:
    possible: bool
    family: Family
    period_checked: int
    obstruction: ForcedPair | None = None


def _options(rank, period, mode, real, split_exponent):
    if type(rank) is not int or rank < 0 or type(period) is not int or period < 1:
        raise ValueError("nonnegative rank and positive period required")
    if mode not in ("quadratic", "linear", "real") or type(real) is not bool:
        raise ValueError("use mode quadratic, linear, or real and a Boolean real-place flag")
    if split_exponent is not None and (mode != "quadratic" or type(split_exponent) is not int or split_exponent < 1):
        raise ValueError("the prescribed split-pairing exponent belongs to quadratic mode")
    degree = 1 if mode == "linear" else 2
    return degree, bool(real and mode != "linear")


def _labels(objects, rank, period, partitions, cross, reference):
    keys = tuple(product(objects, _residues(2, rank)))
    graph = _Components(keys)
    if cross:
        for part in partitions:
            lifted = tuple((i, p) for i, a in part for p in _parities(a, period))
            for key in lifted[1:]:
                graph.join(lifted[0], key)
    else:
        for n, parts in partitions.items():
            for p, part in product(_parities(n, period), parts):
                for i in part[1:]:
                    graph.join((part[0], p), (i, p))
    colors = {key: j + 1 for j, part in enumerate(graph.classes()) for key in part}
    if reference is not None:
        # In same-argument comparisons, changing one label separately
        # at each parity preserves comparisons. Cross-argument reference
        # classes are already connected by their declared equalities.
        if cross:
            base = colors[reference, (0,) * rank]
            return {key: 0 if c == base else c for key, c in colors.items()}
        return {key: 0 if c == colors[reference, key[1]] else c for key, c in colors.items()}
    return colors


def _annihilators(positions, terms, exponent):
    if exponent is None:
        return ()
    c_prime = exponent // gcd(exponent, 2)
    return tuple({i: exponent if term[0] == "mixed" else c_prime}
                 for (obj, term), i in positions.items() if term[0] in ("mixed", "diagonal"))


def _family(objects, rank, degree, coordinates, positions, labels, constants, reference):
    terms = basis_terms(rank, degree)
    orders = tuple(d for d, _ in coordinates)
    if constants:
        orders += (len(set(constants.values())),)
    result = {}
    for obj in objects:
        coefficients = []
        for k, term in enumerate(terms):
            col = positions.get((obj, term))
            ref = positions.get((reference, term)) if reference is not None and k == 0 else None
            values = tuple(((row[col] if col is not None else 0) - (row[ref] if ref is not None else 0)) % d
                           for d, row in coordinates)
            if constants:
                values += (constants[obj] if k == 0 else 0,)
            coefficients.append(values)
        result[obj] = tuple(coefficients)
    return Family(rank, degree, orders, result, labels)


def _objects(objects, reference):
    objects = tuple(objects)
    if not objects or len(set(objects)) != len(objects) or (reference is not None and reference not in objects):
        raise ValueError("provide distinct nonempty object labels and a valid optional reference")
    return objects


def _positions(objects, terms):
    return {key: index for index, key in enumerate(product(objects, terms))}


def _evaluation(positions, terms, obj, argument, degree):
    return {positions[obj, term]: value
            for term, value in zip(terms, binomial_vector(argument, degree))
            if value and (obj, term) in positions}


def same_argument(objects, rank, period, table, *, mode="quadratic", real=True, split_exponent=None,
                  reference=None):
    """Decide a table of comparisons at one common argument.

    table maps every residue tuple to one class label per object, in object
    order. Modes are quadratic connected, linear toric, and real-only.
    split_exponent imposes the fixed split-parameter polar bounds.
    """
    degree, use_labels = _options(rank, period, mode, real, split_exponent)
    objects = _objects(objects, reference)
    residues = _residues(period, rank)
    if table.keys() != set(residues):
        raise ValueError("provide one partition for each residue")
    colors = {}
    for n in residues:
        labels = tuple(table[n])
        if len(labels) != len(objects):
            raise ValueError("one class label per object is required")
        colors[n] = dict(zip(objects, labels))
    partitions = {n: _classes(objects, colors[n].__getitem__) for n in residues}
    labels = _labels(objects, rank, period, partitions, False, reference) if use_labels else {}
    terms = basis_terms(rank, degree)
    constants, positions, coordinates = {}, {}, ()
    if mode != "real":
        graph = _Components(objects)
        for classes in partitions.values():
            for part in classes:
                for i in part[1:]:
                    graph.join(part[0], i)
        components = sorted(graph.classes(), key=lambda part: reference not in part)
        bases = {reference if reference in part else part[0] for part in components}
        if len(components) > 1:
            constants = {i: k for k, part in enumerate(components) for i in part}
        positions = _positions(tuple(i for i in objects if i not in bases), terms)
        stencil = tuple(simplex_points(rank, degree))
        generators = list(_annihilators(positions, terms, split_exponent))
        for n, classes in partitions.items():
            edges = tuple((part[0], i) for part in classes for i in part[1:])
            if not edges:
                continue
            for z in stencil:
                at = tuple(a + period * b for a, b in zip(n, z))
                vectors = {i: _evaluation(positions, terms, i, at, degree) for i in objects}
                generators.extend(_difference(vectors[i], vectors[j]) for i, j in edges)
        coordinates = _finite_coordinates(generators, len(positions))
    result = _family(objects, rank, degree, coordinates, positions, labels, constants, reference)
    checked = lcm(period, result.period)
    for n in _residues(checked, rank):
        residue = tuple(a % period for a in n)
        expected = colors[residue]
        seen = {}
        for i in objects:
            arithmetic, tag = result.arithmetic(i, n), result.label(i, n)
            key = arithmetic, tag
            if key in seen and expected[seen[key]] != expected[i]:
                return Decision(False, result, checked, ForcedPair((seen[key], n), (i, n), arithmetic, tag))
            seen[key] = i
    return Decision(True, result, checked)


def different_arguments(objects, rank, period, table, *, mode="quadratic", real=True, split_exponent=None,
                        reference=None):
    """Decide one partition on all (object, residue) pairs.

    In each positive class, first impose every point's own periodicity
    by forward differences, then join just the base residues of a tree.
    This generates all the lifted cross-argument relations.
    """
    degree, use_labels = _options(rank, period, mode, real, split_exponent)
    objects = _objects(objects, reference)
    residues = _residues(period, rank)
    points = tuple(product(objects, residues))
    if table.keys() != set(points):
        raise ValueError("provide one class label per object and residue")
    if reference is not None and len({table[reference, n] for n in residues}) != 1:
        raise ValueError("the purported constant reference compares differently to itself")
    classes = _classes(points, table.__getitem__)
    labels = _labels(objects, rank, period, classes, True, reference) if use_labels else {}
    terms = basis_terms(rank, degree)
    positions, coordinates = {}, ()
    if mode != "real":
        positions = _positions(objects, terms)
        stencil = tuple(simplex_points(rank, degree))
        generators = list(_annihilators(positions, terms, split_exponent))
        values = {(i, n): _evaluation(positions, terms, i, n, degree) for i, n in points}
        for i, n in points:
            base = values[i, n]
            for z in stencil:
                at = tuple(a + period * b for a, b in zip(n, z))
                generators.append(_difference(_evaluation(positions, terms, i, at, degree), base))
        for part in classes:
            generators.extend(_difference(values[part[0]], values[key]) for key in part[1:])
        coordinates = _finite_coordinates(generators, len(positions), tuple(values.values()))
    result = _family(objects, rank, degree, coordinates, positions, labels, {}, reference)
    checked = lcm(period, 2 if use_labels else 1)
    seen = {}
    for i, n in product(objects, _residues(checked, rank)):
        residue = tuple(a % period for a in n)
        arithmetic, tag = result.arithmetic(i, n), result.label(i, n)
        key = arithmetic, tag
        current = table[i, residue]
        if key in seen:
            obj, other, label = seen[key]
            if label != current:
                return Decision(False, result, checked, ForcedPair((obj, other), (i, n), arithmetic, tag))
        else:
            seen[key] = i, n, current
    return Decision(True, result, checked)


def pairing_exponent(roots_order, cocharacter_actions, cyclotomic_units):
    """Exponent of the equivariant group Hom(mu_w tensor mu_w,S).

    For a cocharacter matrix M and cyclotomic unit u, an image vector
    in (Z/w)^s must satisfy (M-uI)v=0. Actions may be specified by generators.
    """
    if type(roots_order) is not int or roots_order < 1:
        raise ValueError("a positive roots-of-unity order is required")
    matrices = tuple(sp.Matrix(m) for m in cocharacter_actions)
    units = tuple(cyclotomic_units)
    if len(matrices) != len(units) or not matrices:
        raise ValueError("provide one action matrix per generator, including identity if needed")
    dimension = matrices[0].rows
    if any(m.shape != (dimension, dimension) or not all(x.is_Integer for x in m) or abs(m.det()) != 1
           for m in matrices):
        raise ValueError("cocharacter actions must be invertible integral matrices of equal size")
    if any(type(u) is not int or gcd(roots_order, u) != 1 for u in units):
        raise ValueError("cyclotomic exponents must be units at the given order")
    a = sp.Matrix.vstack(*(m - u * sp.eye(dimension) for m, u in zip(matrices, units)))
    columns = ({i: int(x) for i, x in enumerate(a.row(j)) if x} for j in range(a.rows))
    diagonal, _ = _smith(columns, dimension)
    return lcm(*(gcd(roots_order, d) for d in diagonal))


def local_invariant_plan(orders, pairing_bound=None):
    """Formal independent finite-place invariant pairs for realization.

    Return (source coordinate, prime-power order, C-bound,
    doubled-C-bound) per formal pair. The generator has local invariants
    +/-1/order. This records the finite-group part of the construction;
    selecting number-field places and constructing algebras is separate.
    """
    orders = tuple(orders)
    if any(type(m) is not int or m < 2 for m in orders):
        raise ValueError("cyclic factor orders must exceed one")
    if pairing_bound is not None and (type(pairing_bound) is not int or pairing_bound < 1):
        raise ValueError("the pairing bound must be positive")
    result = []
    for i, order in enumerate(orders):
        for p, a in sp.factorint(order).items():
            prime_power = int(p**a)
            mixed = gcd(pairing_bound, prime_power) if pairing_bound is not None else prime_power
            diagonal = gcd(pairing_bound // gcd(pairing_bound, 2), prime_power) if pairing_bound is not None else prime_power
            result.append((i, prime_power, mixed, diagonal))
    return tuple(result)


def cyclotomic_norm_parameters(order):
    """A conductor and inert prime for a degree-order cyclic field over Q."""
    if type(order) is not int or order < 2:
        raise ValueError("use a nontrivial cyclic order")
    conductor = int(sp.nextprime(order))
    while (conductor - 1) % order:
        conductor = int(sp.nextprime(conductor))
    factors = tuple(sp.factorint(order))
    degree = (conductor - 1) // order
    prime = 2
    while True:
        image = pow(prime, degree, conductor)
        if prime != conductor and all(pow(image, order // p, conductor) != 1 for p in factors):
            return conductor, prime
        prime = int(sp.nextprime(prime))
