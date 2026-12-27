"""Exact finite algebra of the colored cancellation test from four sites on.

Provide a table separately for each intermediate field. A coordinate's
character is its vector of exponents on ordered color generators, modulo
color_exponent. Marks and translations are represented using a primitive
b-th root, b = lcm(2, color_exponent). A mark can be a rational number or a
sparse map from phase exponents to rational coefficients.

Each supplied translation row is an admissible boundary-zero arithmetic
shift before imposing a support mask. Use None at a coordinate if its
restriction is outside the specified color group. Supply all candidate
rows needed for these intersections, rather than only generators before
the restrictions. Alternatively pass a LocalInvariantTranslations builder
to solve the arithmetic congruences directly from local data.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, lcm

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


@dataclass(frozen=True)
class Coordinate:
    triple: tuple
    subgroup: frozenset
    character: tuple

    @property
    def trivial(self):
        return not any(self.character)


@dataclass(frozen=True)
class TestResult:
    mask: tuple
    survivors: tuple
    classes: tuple
    character: tuple | None
    characters_tested: int

    @property
    def passes(self):
        return self.character is None


def _dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def _scaled_sum(left, right, scale, modulus):
    return tuple((a + scale * b) % modulus for a, b in zip(left, right))


def _modular_kernel(width, modulus, equations):
    equations = tuple(row for row in equations if any(row))
    if equations:
        a = DomainMatrix.from_Matrix(sp.Matrix(equations)).convert_to(sp.ZZ)
        diagonal, _, right = smith_normal_decomp(a)
        d, v = diagonal.to_Matrix(), right.to_Matrix()
    else:
        return tuple(tuple(int(i == j) for j in range(width)) for i in range(width)) if modulus > 1 else ()
    generators = []
    for i in range(width):
        a = int(d[i, i]) if i < d.rows else 0
        step = modulus // gcd(a, modulus)
        if step != modulus:
            generators.append(tuple(int(c) * step % modulus for c in v[:, i]))
    return tuple(generators)


def _quotient_character_images(width, modulus, translations, phases):
    """Return the image of the annihilator, with one character for each image."""
    characters = {(0,) * len(phases): (0,) * width}
    for generator in _modular_kernel(width, modulus, translations):
        image = tuple(_dot(generator, p) % modulus for p in phases)
        if not any(image):
            continue
        order = lcm(*(modulus // gcd(x, modulus) for x in image))
        new_characters = dict(characters)
        for old, representative in characters.items():
            for n in range(1, order):
                value = _scaled_sum(old, image, n, modulus)
                if value not in new_characters:
                    new_characters[value] = _scaled_sum(representative, generator, n, modulus)
        characters = new_characters
    return tuple(sorted(characters.items()))


class LocalInvariantTranslations:
    """Compute the arithmetic phase subgroup for each mask by modular linear algebra.

    place_types lists the chosen base-field places as finite, real or complex.
    place_degrees[H] lists (base-place index, local degree) for each place of
    the fixed field of H over this finite list. Every required place, including
    the cyclic representatives, must be supplied by the caller. The list of
    generators of B[F,H] uses one rational invariant in Q/Z per such place.
    A missing color-group key means the trivial group. Generator lists may be
    redundant; character vectors are checked against their relations.
    """

    def __init__(self, extension_degree, place_types, place_degrees, color_generators):
        if not isinstance(extension_degree, int) or extension_degree < 1:
            raise ValueError("a positive splitting-field degree is required")
        self.degree = extension_degree
        self.place_types = tuple(place_types)
        if not self.place_types or any(t not in {"finite", "real", "complex"} for t in self.place_types):
            raise ValueError("supply the types of the selected base places")
        self.places = {h: tuple(places) for h, places in place_degrees.items()}
        for h, places in self.places.items():
            if not h or extension_degree % len(h):
                raise ValueError("subgroup sizes must divide the splitting-field degree")
            totals = [0] * len(self.place_types)
            for v, degree in places:
                if (not isinstance(v, int) or not 0 <= v < len(totals)
                        or not isinstance(degree, int) or degree < 1
                        or (self.place_types[v] == "real" and degree not in (1, 2))
                        or (self.place_types[v] == "complex" and degree != 1)):
                    raise ValueError("invalid place restriction or local degree")
                totals[v] += degree
            if any(d != extension_degree // len(h) for d in totals):
                raise ValueError("local degrees must sum to the fixed-field degree over each place")
        self.colors = {}
        for (triple, h), generators in color_generators.items():
            if h not in self.places:
                raise ValueError("each color group needs a place table")
            vectors = []
            for generator in generators:
                generator = tuple(generator)
                if any(isinstance(x, (float, sp.Float)) for x in generator):
                    raise ValueError("local invariants must be exact rationals")
                vector = tuple(Fraction(x) % 1 for x in generator)
                if len(vector) != len(self.places[h]) or sum(vector) % 1:
                    raise ValueError("color invariants need one entry per place and total zero")
                for (v, degree), x in zip(self.places[h], vector):
                    kind = self.place_types[v]
                    if ((kind == "complex" or kind == "real" and degree == 2) and x
                            or kind == "real" and degree == 1 and 2 * x % 1):
                        raise ValueError("invalid invariant at an archimedean place")
                vectors.append(vector)
            self.colors[triple, h] = tuple(vectors)
        self._kernels = {}

    def validate(self, coordinates, exponent):
        groups = {}
        for coord in coordinates:
            groups.setdefault((coord.triple, coord.subgroup), []).append(coord.character)
        if any(key[1] not in self.places for key in groups) or self.colors.keys() - groups.keys():
            raise ValueError("the invariant tables must match the coordinate system")
        for key, characters in groups.items():
            # A vector of zero exponents may use the legacy placeholder for a trivial group.
            vectors = self.colors.get(key, ())
            if any(exponent % x.denominator for vector in vectors for x in vector):
                raise ValueError("the color exponent does not kill the supplied invariants")
            equations = (tuple(int(exponent * x) for x in row) for row in zip(*vectors))
            relations = _modular_kernel(len(vectors), exponent, equations)
            for character in characters:
                if (vectors and len(character) != len(vectors) or not vectors and any(character)
                        or any(_dot(character, r) % exponent for r in relations)):
                    raise ValueError("the character does not define a character of its color group")

    def generators(self, triples, coordinates, exponent):
        """Return phase generators for the indicated coordinates, in their order."""
        active = tuple(dict.fromkeys((c.triple, c.subgroup) for c in coordinates))
        key = (triples, frozenset(active), exponent)
        if key not in self._kernels:
            self._kernels[key] = self._solve(triples, active, exponent)
        kernel, columns = self._kernels[key]
        b = lcm(2, exponent)
        phases = {tuple(b // exponent * sum(c * vector[j] for c, j in
                                            zip(coordinate.character, columns[coordinate.triple, coordinate.subgroup])) % b
                        for coordinate in coordinates) for vector in kernel}
        return tuple(sorted(p for p in phases if any(p)))

    def _solve(self, triples, active, exponent):
        modulus = exponent * self.degree
        sites = tuple(dict.fromkeys(v for triple in triples for v in triple))
        order = {v: i for i, v in enumerate(sites)}
        nv = len(self.place_types)
        triangle_columns = {f: i * nv for i, f in enumerate(triples)}
        width = len(triples) * nv
        colors = {}
        for key in active:
            size = len(self.colors.get(key, ()))
            colors[key] = tuple(range(width, width + size))
            width += size

        def add(equations, terms):
            row = [0] * width
            for j, a in terms:
                row[j] += a
            equations.append(row)

        equations = []
        boundary = {pair: [] for pair in combinations(sites, 2)}
        for f in triples:
            start = triangle_columns[f]
            add(equations, ((start + v, 1) for v in range(nv)))
            for v, kind in enumerate(self.place_types):
                if kind != "finite":
                    add(equations, ((start + v, 2 if kind == "real" else 1),))
            for i in range(3):
                x, y = f[:i] + f[i + 1:]
                forward = order[x] < order[y]
                boundary[(x, y) if forward else (y, x)].append((start, (-1)**i * (1 if forward else -1)))
        for terms in boundary.values():
            for v in range(nv):
                add(equations, ((start + v, sign) for start, sign in terms))
        for f, h in active:
            columns = colors[f, h]
            vectors = self.colors.get((f, h), ())
            for w, (v, degree) in enumerate(self.places[h]):
                add(equations, [(triangle_columns[f] + v, degree),
                                *((j, -int(modulus * x[w])) for j, x in zip(columns, vectors))])
        return _modular_kernel(width, modulus, equations), colors


class ColoredTest:
    """Admissible support masks, phase classes and Fourier tests at one field."""

    def __init__(self, coordinates, rows, color_exponent, *, translations=(), transports=(), invariant_translations=None):
        self.coordinates = tuple(coordinates)
        self.exponent = color_exponent
        if not isinstance(color_exponent, int) or color_exponent < 1:
            raise ValueError("a positive common color exponent is required")
        self.b = lcm(2, color_exponent)
        self.field = sp.QQ if self.b == 2 else sp.QQ.cyclotomic_field(self.b)
        root = -self.field.one if self.b == 2 else self.field.unit
        self.roots = tuple(root**j for j in range(self.b))
        self.root_positions = {root: i for i, root in enumerate(self.roots)}
        width = len(self.coordinates)
        self.index = {c: i for i, c in enumerate(self.coordinates)}
        triples = {c.triple for c in self.coordinates}
        sites = set().union(*map(set, triples))
        if (len(sites) < 4 or len(triples) != comb(len(sites), 3)
                or len({frozenset(t) for t in triples}) != len(triples) or len(self.index) != width
                or any(len(triple) != 3 or len(set(triple)) != 3 for triple in triples)):
            raise ValueError("provide distinct coordinates on every triple of a system of at least four sites")
        self.triples = tuple(dict.fromkeys(c.triple for c in self.coordinates))
        subgroups = {c.subgroup for c in self.coordinates}
        identities = {h for h in subgroups if len(h) == 1}
        if len(identities) != 1:
            raise ValueError("subgroups must contain a common listed identity subgroup")
        identity = identities.pop()
        if any(not identity <= h for h in subgroups):
            raise ValueError("subgroups must contain a common listed identity subgroup")
        trivial = {}
        for i, c in enumerate(self.coordinates):
            if any(not isinstance(x, int) or not 0 <= x < color_exponent for x in c.character):
                raise ValueError("character exponents must be in the specified residue range")
            if c.trivial:
                if (c.triple, c.subgroup) in trivial:
                    raise ValueError("exactly one trivial character is required for each triple and subgroup")
                trivial[c.triple, c.subgroup] = i
        if len(trivial) != len(triples) * len(subgroups):
            raise ValueError("trivial characters must be listed for every triple and subgroup")

        transports = tuple(tuple(p) for p in transports)
        if any(set(p) != set(range(width)) or len(p) != width for p in transports):
            raise ValueError("transport must be a permutation of the coordinate indices")
        if any(self.coordinates[i].triple != self.coordinates[j].triple for p in transports for i, j in enumerate(p)):
            raise ValueError("arithmetic transport preserves the ordered triple")
        requirements = []
        for i, c in enumerate(self.coordinates):
            needs = {i, *(p[i] for p in transports)}
            needs |= {trivial[c.triple, h] for h in subgroups if h <= c.subgroup}
            for u in range(1, color_exponent):
                if gcd(u, color_exponent) == 1:
                    moved = Coordinate(c.triple, c.subgroup, tuple(u * x % color_exponent for x in c.character))
                    if moved not in self.index:
                        raise ValueError("the coordinate table must contain cyclotomic conjugates")
                    needs.add(self.index[moved])
            requirements.append(needs)
        self.closures = tuple(self._close({i}, requirements) for i in range(width))
        self.mandatory = self._close({trivial[t, identity] for t in triples}, requirements)

        self.rows = {}
        for name, values in rows.items():
            values = tuple(values)
            if len(values) != width:
                raise ValueError("one mark per coordinate is required for every full digit")
            self.rows[name] = tuple(self._element(a) for a in values)
        self.translations = tuple(tuple(t) for t in translations)
        self.invariant_translations = invariant_translations
        if invariant_translations is not None:
            if self.translations:
                raise ValueError("use either supplied translations or invariant data, not both")
            invariant_translations.validate(self.coordinates, self.exponent)
        for t in self.translations:
            if (len(t) != width or any(x is not None and not isinstance(x, int) for x in t)
                    or any(c.trivial and x is not None and x % self.b for c, x in zip(self.coordinates, t))):
                raise ValueError("translations require one phase per coordinate and phase zero on trivial characters")
            available = {}
            for c, x in zip(self.coordinates, t):
                key = c.triple, c.subgroup
                if available.setdefault(key, x is not None) != (x is not None):
                    raise ValueError("availability of a translation is shared by all characters of a color group")

    @staticmethod
    def _close(indices, requirements):
        indices = set(indices)
        queue = list(indices)
        for i in queue:
            for j in requirements[i] - indices:
                indices.add(j)
                queue.append(j)
        return frozenset(indices)

    def _element(self, value):
        if isinstance(value, dict):
            return sum((self._element(c) * self.roots[power % self.b] for power, c in value.items()),
                       self.field.zero)
        if isinstance(value, float) or isinstance(value, sp.Basic) and value.has(sp.Float):
            raise ValueError("arithmetic marks must be exact")
        return self.field.convert(value)

    def admissible_masks(self):
        """Enumerate exactly the masks closed under the three admissibility rules."""
        queue = deque([self.mandatory])
        seen = {self.mandatory}
        while queue:
            mask = queue.popleft()
            yield tuple(sorted(mask))
            for i, closure in enumerate(self.closures):
                if i not in mask:
                    larger = mask | closure
                    if larger not in seen:
                        seen.add(larger)
                        queue.append(larger)

    def allowed_translations(self, mask):
        """Return generators for the allowed phase subgroup after restriction to mask."""
        if self.invariant_translations is not None:
            return self.invariant_translations.generators(self.triples, tuple(self.coordinates[i] for i in mask),
                                                          self.exponent)
        return tuple(sorted({tuple(t[i] % self.b for i in mask) for t in self.translations
                             if all(t[i] is not None for i in mask)}))

    def _classes(self, survivors, mask):
        classes = []
        for name in survivors:
            vector = tuple(self.rows[name][i] for i in mask)
            for representative, part in classes:
                ratios = tuple(self.root_positions.get(self.field.quo(x, y)) for x, y in zip(vector, representative))
                if None not in ratios:
                    part.append((name, ratios))
                    break
            else:
                classes.append((vector, [(name, (0,) * len(mask))]))
        return tuple(tuple(part) for _, part in classes)

    def check_mask(self, mask):
        """Return a certificate for one admissible mask, with a character on failure."""
        mask = tuple(sorted(set(mask)))
        indices = set(mask)
        if (not self.mandatory <= indices
                or any(i < 0 or i >= len(self.coordinates) or not self.closures[i] <= indices for i in mask)):
            raise ValueError("the requested coordinate mask is not admissible")
        survivors = tuple(t for t, row in self.rows.items() if all(row[i] for i in mask))
        classes = self._classes(survivors, mask)
        phases = tuple(sorted({p for part in classes for _, p in part}))
        phase_index = {p: i for i, p in enumerate(phases)}
        translations = self.allowed_translations(mask)
        tested = 0
        for image, character in _quotient_character_images(len(mask), self.b, translations, phases):
            tested += 1
            if not any(sum((self.roots[image[phase_index[p]]] for _, p in part), self.field.zero)
                       for part in classes):
                return TestResult(mask, survivors, classes, character, tested)
        return TestResult(mask, survivors, classes, None, tested)

    def first_failure(self):
        """Check every admissible mask, returning the first obstruction or None."""
        for mask in self.admissible_masks():
            result = self.check_mask(mask)
            if not result.passes:
                return result
        return None


def first_field_failure(tables):
    """Return a field name and certificate, given all intermediate-field tables."""
    for field, table in tables.items():
        failure = table.first_failure()
        if failure is not None:
            return field, failure
    return None
