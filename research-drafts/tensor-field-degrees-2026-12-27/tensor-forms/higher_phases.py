"""Finite five-site cancellation criteria from higher-phases.tex.

Inputs are finite Galois actions and precomputed Brauer color data. Sites
are numbered 0 through 4, and colors and facet letters are tuples in
products of cyclic groups. This module performs no number-field searches.
"""

from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import gcd, lcm

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


PAIRS = tuple(combinations(range(5), 2))


@dataclass(frozen=True)
class PointedAlphabet:
    """An arbitrary finite alphabet with fixed origin, for the phase graph."""

    letters: tuple
    zero: object

    def __post_init__(self):
        if self.zero not in self.letters or len(set(self.letters)) != len(self.letters):
            raise ValueError("letters must be distinct and include the origin")

    def elements(self):
        return iter(self.letters)


@dataclass(frozen=True)
class AbelianGroup:
    moduli: tuple = ()

    def __post_init__(self):
        if any(type(n) is not int or n < 2 for n in self.moduli):
            raise ValueError("cyclic factors need integral orders at least two")

    @property
    def zero(self):
        return (0,) * len(self.moduli)

    @property
    def exponent(self):
        return lcm(*self.moduli)

    def elements(self):
        return product(*(range(n) for n in self.moduli))

    def basis(self):
        return (tuple(int(i == j) for j in range(len(self.moduli))) for i in range(len(self.moduli)))

    def contains(self, a):
        return (isinstance(a, tuple) and len(a) == len(self.moduli)
                and all(type(t) is int and 0 <= t < n for t, n in zip(a, self.moduli)))

    def add(self, a, b):
        return tuple((x + y) % n for x, y, n in zip(a, b, self.moduli))

    def sub(self, a, b):
        return tuple((x - y) % n for x, y, n in zip(a, b, self.moduli))

    def order(self, a):
        return lcm(*(n // gcd(x, n) for x, n in zip(a, self.moduli)))

    def pair(self, character, a, modulus):
        return sum(x * y * (modulus // n) for x, y, n in zip(character, a, self.moduli)) % modulus


class GaloisGroup:
    """Finite group multiplication on the indices 0,...,|G|-1, identity 0."""

    def __init__(self, multiplication):
        self.multiplication = tuple(map(tuple, multiplication))
        g = tuple(range(len(self.multiplication)))
        self.elements = g
        if not g or self.multiplication[0] != g or any(
                len(row) != len(g) or row[0] != a or set(row) != set(g)
                for a, row in enumerate(self.multiplication)):
            raise ValueError("invalid group multiplication table")
        if any(self.mul(self.mul(a, b), c) != self.mul(a, self.mul(b, c)) for a, b, c in product(g, repeat=3)):
            raise ValueError("group multiplication must be associative")
        self.inverse = tuple(row.index(0) for row in self.multiplication)
        self.identity = frozenset({0})
        self.whole = frozenset(g)
        groups = {self.identity}
        queue = deque(groups)
        while queue:
            h = queue.popleft()
            for a in self.whole - h:
                larger = h | {a}
                while True:
                    closed = larger | {self.mul(x, y) for x, y in product(larger, repeat=2)}
                    if closed == larger:
                        break
                    larger = closed
                if larger not in groups:
                    groups.add(larger)
                    queue.append(larger)
        self.subgroups = tuple(sorted(groups, key=lambda h: (len(h), tuple(sorted(h)))))

    def mul(self, a, b):
        return self.multiplication[a][b]

    def conjugate(self, g, h):
        return frozenset(self.mul(self.mul(g, x), self.inverse[g]) for x in h)

    def cosets(self, h):
        remaining = set(self.elements)
        while remaining:
            g = min(remaining)
            coset = frozenset(self.mul(g, a) for a in h)
            remaining -= coset
            yield g, coset


@dataclass(frozen=True)
class Decision:
    """Passing assignment or separating row character, with row labels for replay.

    A None verdict indicates that only a sufficient obstruction test ran,
    or that the conditional data fall outside the stated hypotheses.
    Coordinates and assignments use residues modulo modulus.
    """

    passes: bool | None
    reason: str
    modulus: int = 1
    assignment: dict | None = None
    certificate: dict | None = None


class ModularSystem:
    """Sparse rows encoding a homomorphism into a power of Z/modulus."""

    def __init__(self, modulus):
        if type(modulus) is not int or modulus < 1:
            raise ValueError("positive modulus required")
        self.modulus = modulus
        self.unknowns = []
        self.labels = []
        self.rows = []
        self.rhs = []
        self._unknown_labels = set()
        self._row_labels = set()

    def add_unknown(self, label, order):
        if type(order) is not int or order < 1 or self.modulus % order or label in self._unknown_labels:
            raise ValueError("unknown labels must be distinct and orders must divide the ambient modulus")
        index = len(self.unknowns)
        self._unknown_labels.add(label)
        self.unknowns.append((label, order))
        return index

    def add_row(self, label, row, rhs):
        if label in self._row_labels or type(rhs) is not int or any(type(x) is not int for x in row.values()):
            raise ValueError("rows require distinct labels and integer coefficients and right-hand sides")
        residue = {col: value % self.modulus for col, value in row.items() if value % self.modulus}
        if any(not 0 <= col < len(self.unknowns) or value * self.unknowns[col][1] % self.modulus
               for col, value in residue.items()):
            raise ValueError("row does not define a map on the unknown cyclic factors")
        rhs %= self.modulus
        self._row_labels.add(label)
        if residue or rhs:
            self.labels.append(label)
            self.rows.append(residue)
            self.rhs.append(rhs)

    def solve(self):
        height, width = len(self.rows), len(self.unknowns)
        m = self.modulus
        if not any(self.rhs):
            return Decision(True, "solvable", m, {label: 0 for label, _ in self.unknowns})
        a = DomainMatrix(dict(enumerate(self.rows)), (height, width), sp.ZZ)
        if width:
            diagonal, left, right = (p.to_Matrix() for p in smith_normal_decomp(a))
        else:
            diagonal, left, right = sp.zeros(height, 0), sp.eye(height), sp.zeros(0, 0)
        transformed = left * sp.Matrix(self.rhs)
        y = sp.zeros(width, 1)
        for i, entry in enumerate(transformed):
            pivot = int(diagonal[i, i]) if i < width else 0
            divisor = gcd(m, pivot)
            residue = int(entry) % m
            if residue % divisor:
                witness = {label: int(value) * (m // divisor) % m for label, value in zip(self.labels, left.row(i))}
                return Decision(False, "linear obstruction", m, certificate={k: v for k, v in witness.items() if v})
            reduced = m // divisor
            if reduced > 1:
                y[i] = (residue // divisor) * pow(pivot // divisor, -1, reduced) % reduced
        values = right * y
        return Decision(True, "solvable", m, {label: int(x) % order
                                              for (label, order), x in zip(self.unknowns, values)})


class FiveSiteData:
    """Five pointed facet alphabets, group actions, and local color groups.

    actions[i][g] is a map (dict) from facet i to itself. Restriction
    callbacks take (source_subgroup, target_subgroup, color); transport
    callbacks take (group_element, source_subgroup, color). Constant
    color tables may omit both callbacks. Arithmetic callbacks must give
    compatible homomorphisms, and list marks must come from colored sets.
    The quadratic decisions require facet alphabets with abelian groups.
    """

    def __init__(self, galois, facets, actions, colors, *, restriction=None, transport=None):
        self.galois = galois
        self.facets = tuple(facets)
        self.actions = tuple(tuple(map(dict, action)) for action in actions)
        self.colors = dict(colors)
        self.restriction = restriction or (lambda _h, _j, c: c)
        self.transport = transport or (lambda _g, _h, c: c)
        if len(self.facets) != 5 or len(self.actions) != 5 or set(self.colors) != set(galois.subgroups):
            raise ValueError("five facets and a color group at every subgroup are required")
        self.letters = tuple(tuple(y.elements()) for y in self.facets)
        for y, letters, action in zip(self.facets, self.letters, self.actions):
            if len(action) != len(galois.elements) or any(set(p) != set(letters) or set(p.values()) != set(letters)
                                                        for p in action):
                raise ValueError("facet actions must be permutations of the whole alphabet")
            if any(action[0][a] != a for a in letters) or any(
                    action[galois.mul(g, h)][a] != action[g][action[h][a]]
                    for g, h, a in product(galois.elements, galois.elements, letters)):
                raise ValueError("the supplied facet maps must define actions")
            if any(p[y.zero] != y.zero for p in action):
                raise ValueError("each facet origin must be fixed")
            if isinstance(y, AbelianGroup) and any(
                    p[y.add(a, b)] != y.add(p[a], p[b]) for p, a, b in product(action, letters, letters)):
                raise ValueError("facet actions must preserve the abelian groups")
        self._stabilizers = {(i, a): frozenset(g for g in galois.elements if self.act(i, g, a) == a)
                             for i in range(5) for a in self.letters[i]}
        self._fixed = {(i, h): tuple(a for a in self.letters[i] if h <= self.stabilizer(i, a))
                       for i in range(5) for h in galois.subgroups}
        self._representatives = {}
        for i in range(5):
            for a in self.letters[i]:
                if (i, a) not in self._representatives:
                    for g in galois.elements:
                        self._representatives.setdefault((i, self.act(i, g, a)), (a, g))

    @property
    def modulus(self):
        return lcm(2, *(c.exponent for c in self.colors.values()))

    def act(self, i, g, a):
        return self.actions[i][g][a]

    def stabilizer(self, i, a):
        return self._stabilizers[i, a]

    def fixed(self, i, h):
        return self._fixed[i, h]

    def require_abelian_facets(self):
        if any(not isinstance(y, AbelianGroup) for y in self.facets):
            raise ValueError("this test requires an abelian group at every facet")

    def table_keys(self):
        return ((i, j, h, v, w) for i, j in PAIRS for h in self.galois.subgroups
                for v, w in product(self.fixed(i, h), self.fixed(j, h)))

    def pair_representatives(self):
        for i, j in PAIRS:
            seen = set()
            for v, w in product(self.letters[i], self.letters[j]):
                if (v, w) not in seen:
                    seen.update((self.act(i, g, v), self.act(j, g, w)) for g in self.galois.elements)
                    yield i, j, self.stabilizer(i, v) & self.stabilizer(j, w), v, w

    def color_tables(self, tables):
        """Validate and complete data specified only at maximal contexts.

        All supplied lower values are checked against restriction, and all
        transported values against the given arithmetic transport.
        """
        result = {}
        for i, j, h, a, b in self.pair_representatives():
            seed = (i, j, h, a, b)
            if seed not in tables or not self.colors[h].contains(tables[seed]):
                raise ValueError("provide a valid color at each maximal pair representative")
            for g in self.galois.elements:
                source = self.galois.conjugate(g, h)
                v, w = self.act(i, g, a), self.act(j, g, b)
                color = self.transport(g, h, tables[seed])
                for target in self.galois.subgroups:
                    if target <= source:
                        key = (i, j, target, v, w)
                        value = self.restriction(source, target, color)
                        if not self.colors[target].contains(value) or result.get(key, value) != value:
                            raise ValueError("incompatible color restriction or transport")
                        result[key] = value
        if any(key not in result or result[key] != value for key, value in tables.items()):
            raise ValueError("inconsistent supplied color table")
        return result

    def color_marks(self, marks):
        """Validate the fixed-point histogram at every subgroup and context."""
        expected = set(self.table_keys())
        if marks.keys() != expected:
            raise ValueError("provide one histogram per subgroup and fixed pair")
        result = {}
        for (i, j, h, a, b), counts in marks.items():
            if any(not self.colors[h].contains(c) or type(n) is not int or n < 0 for c, n in counts.items()):
                raise ValueError("histogram counts must be nonnegative integers on the local color group")
            result[i, j, h, a, b] = Counter({c: n for c, n in counts.items() if n})
            if h == self.galois.identity and not result[i, j, h, a, b]:
                raise ValueError("geometric conditional lists must be nonempty")
        for (i, j, h, a, b), counts in result.items():
            for g in self.galois.elements:
                # For local arithmetic data transport is an isomorphism.
                transported = Counter()
                for c, n in counts.items():
                    transported[self.transport(g, h, c)] += n
                key = (i, j, self.galois.conjugate(g, h), self.act(i, g, a), self.act(j, g, b))
                if result[key] != transported:
                    raise ValueError("fixed-point histograms violate transport")
        return result


def _add_pair(data, i, j, a, b):
    return data.facets[i].add(a[0], b[0]), data.facets[j].add(a[1], b[1])


def _polar(data, i, j, values, subtract, a, b):
    origin = data.facets[i].zero, data.facets[j].zero
    return subtract(subtract(values[_add_pair(data, i, j, a, b)], values[a]),
                    subtract(values[b], values[origin]))


def _fixed_generators(group, elements):
    generated = {group.zero}
    for a in elements:
        if a not in generated:
            yield a
            layer = generated
            while True:
                layer = {group.add(x, a) for x in layer}
                if layer <= generated:
                    break
                generated |= layer


def _quadratic(data, i, j, h, values, zero, add, sub):
    left = tuple(_fixed_generators(data.facets[i], data.fixed(i, h)))
    right = tuple(_fixed_generators(data.facets[j], data.fixed(j, h)))
    generators = tuple((v, data.facets[j].zero) for v in left) + tuple((data.facets[i].zero, w) for w in right)
    points = tuple(values)
    origin = data.facets[i].zero, data.facets[j].zero
    for v in points:
        if _polar(data, i, j, values, sub, v, origin) != zero:
            return False
        for g in generators:
            step = _polar(data, i, j, values, sub, v, g)
            for x in points:
                total = _polar(data, i, j, values, sub, v, _add_pair(data, i, j, x, g))
                if total != add(_polar(data, i, j, values, sub, v, x), step):
                    return False
    return True


class _Unknowns:
    def __init__(self, data, system):
        self.data = data
        reps = tuple(key for key, (v, g) in data._representatives.items() if key[1] == v and g == 0)
        self.u, self.t = {}, {}
        for i, v in reps:
            h = data.stabilizer(i, v)
            c = data.colors[h]
            self.u[i, v] = tuple((system.add_unknown(("u", i, v, d), n), b)
                                 for d, (n, b) in enumerate(zip(c.moduli, c.basis())))
            self.t[i, v] = tuple((system.add_unknown(("t", i, v, b), data.facets[i].order(b)), b)
                                 for b in _fixed_generators(data.facets[i], data.fixed(i, h)))

    def restricted_colors(self, i, v, h):
        data = self.data
        old, g = data._representatives[i, v]
        source, target = data.stabilizer(i, old), data.stabilizer(i, v)
        for col, color in self.u[i, old]:
            yield col, data.restriction(target, h, data.transport(g, source, color))

    def facet_values(self, i, v):
        old, g = self.data._representatives[i, v]
        for col, letter in self.t[i, old]:
            yield col, self.data.act(i, g, letter)


def original_system(data, tables):
    """Return the exact hp:original system, or raise if a table is nonquadratic."""
    data.require_abelian_facets()
    tables = data.color_tables(tables)
    by_context = {}
    for (i, j, h, a, b), color in tables.items():
        by_context.setdefault((i, j, h), {})[a, b] = color
    for (i, j, h), values in by_context.items():
        c = data.colors[h]
        if not _quadratic(data, i, j, h, values, c.zero, c.add, c.sub):
            raise ValueError(f"nonquadratic color table at {(i, j, h)}")
    system = ModularSystem(data.modulus)
    unknowns = _Unknowns(data, system)
    for i, j, h, v, w in data.pair_representatives():
        c = data.colors[h]
        values = by_context[i, j, h]
        a0, b0 = data.facets[i].zero, data.facets[j].zero
        point = v, w
        rhs = c.sub(values[point], values[a0, b0])
        coefficients = {}
        for axis, sign, value in ((i, 1, v), (j, -1, w)):
            for col, color in unknowns.restricted_colors(axis, value, h):
                coefficients[col] = tuple(sign * x for x in color)
            for col, letter in unknowns.facet_values(axis, value):
                direction = (letter, b0) if axis == i else (a0, letter)
                coefficients[col] = _polar(data, i, j, values, c.sub, point, direction)
        for k, n in enumerate(c.moduli):
            step = system.modulus // n
            system.add_row((i, j, h, v, w, k), {col: step * x[k] for col, x in coefficients.items()}, step * rhs[k])
    return system


def decide_original(data, tables):
    return original_system(data, tables).solve()


def _fourier_tables(data, marks):
    """Extract phase exponent tables in Q(zeta_m), with exact arithmetic."""
    marks = data.color_marks(marks)
    modulus = data.modulus
    # The modulus is even. All roots of unity in this cyclotomic field
    # are powers of its chosen primitive root.
    field = sp.QQ if modulus == 2 else sp.QQ.cyclotomic_field(modulus)
    root = -field.one if modulus == 2 else field.unit
    roots = tuple(root**j for j in range(modulus))
    positions = {z: j for j, z in enumerate(roots)}
    sums = {}
    for (i, j, h, a, b), counts in marks.items():
        group = data.colors[h]
        for chi in group.elements():
            values = sums.setdefault((i, j, h, chi), {})
            values[a, b] = sum((n * roots[group.pair(chi, c, modulus)] for c, n in counts.items()), field.zero)
    for index, values in sums.items():
        if not any(values.values()):
            return Decision(False, "identically zero Fourier entry", modulus, certificate={index: 1})
    phases = {}
    for index, values in sums.items():
        i, j, h, _ = index
        origin = data.facets[i].zero, data.facets[j].zero
        if not all(values.values()):
            return Decision(None, f"Fourier entry has mixed zero support at {index}", modulus)
        phase = {key: positions.get(field.quo(value, values[origin])) for key, value in values.items()}
        if None in phase.values():
            return Decision(None, f"Fourier ratio is not a root of unity at {index}", modulus)
        if not _quadratic(data, i, j, h, phase, 0, lambda a, b: (a + b) % modulus,
                          lambda a, b: (a - b) % modulus):
            return Decision(None, f"nonquadratic Fourier phase at {index}", modulus)
        phases[index] = phase
    return phases


def conditional_system(data, marks):
    """Return the exact hp:lists-main system, or an early Decision.

    A zero Fourier coordinate suffices to prove failure. Mixed support,
    non-root ratios, and nonquadratic phases are outside this criterion.
    """
    data.require_abelian_facets()
    phases = _fourier_tables(data, marks)
    if isinstance(phases, Decision):
        return phases
    m = data.modulus
    system = ModularSystem(m)
    unknowns = _Unknowns(data, system)
    sub = lambda a, b: (a - b) % m
    for (i, j, h, chi), values in phases.items():
        c = data.colors[h]
        a0, b0 = data.facets[i].zero, data.facets[j].zero
        for (v, w), rhs in values.items():
            coefficients = {}
            for axis, sign, value in ((i, 1, v), (j, -1, w)):
                for col, color in unknowns.restricted_colors(axis, value, h):
                    coefficients[col] = sign * c.pair(chi, color, m)
                for col, letter in unknowns.facet_values(axis, value):
                    direction = (letter, b0) if axis == i else (a0, letter)
                    coefficients[col] = _polar(data, i, j, values, sub, (v, w), direction)
            system.add_row((i, j, h, chi, v, w), coefficients, rhs)
    return system


def decide_conditional(data, marks):
    result = conditional_system(data, marks)
    return result if isinstance(result, Decision) else result.solve()


@dataclass(frozen=True)
class EdgeOrbit:
    start: tuple
    end: tuple
    stabilizer: frozenset


class EquivariantGraph:
    """Five-type graph. Each EdgeOrbit contributes a separate copy of G/H."""

    def __init__(self, galois, actions, edge_orbits):
        self.galois = galois
        self.actions = actions
        self.orbits = tuple(edge_orbits)
        self.vertices = tuple((i, v) for i, action in enumerate(actions) for v in action[0])
        self.stars = {vertex: [] for vertex in self.vertices}
        self.edges = {}
        self.representatives = {}
        for z in self.vertices:
            if z not in self.representatives:
                for g in galois.elements:
                    self.representatives.setdefault(self.act(g, z), (z, g))
        for e, orbit in enumerate(self.orbits):
            z, w, h = orbit.start, orbit.end, orbit.stabilizer
            if (z not in self.stars or w not in self.stars or z[0] >= w[0]
                    or h not in galois.subgroups or not h <= self.stabilizer(z) & self.stabilizer(w)):
                raise ValueError("orient edge orbits by type and require their subgroup to fix both endpoints")
            for g, _ in galois.cosets(h):
                start, end = self.act(g, z), self.act(g, w)
                self.edges[e, g] = start, end
                self.stars[start].append(((e, g), 1))
                self.stars[end].append(((e, g), -1))

    def act(self, g, vertex):
        i, v = vertex
        return i, self.actions[i][g][v]

    def stabilizer(self, vertex):
        return frozenset(g for g in self.galois.elements if self.act(g, vertex) == vertex)

    @classmethod
    def on_letters(cls, data, extra=()):
        """Include a full-intersection edge orbit for each pair, plus extra ones."""
        return cls(data.galois, data.actions, (*(
            EdgeOrbit((i, v), (j, w), h) for i, j, h, v, w in data.pair_representatives()), *extra))


@dataclass(frozen=True)
class FacetCorrections:
    """One supported orbit coordinate for each (vertex, letter) orbit.

    Circulations are indexed by the representative pair and contain
    residues on geometric edge indices. A request evaluates the pullback
    by summing that circulation over its representative fiber.
    """

    modulus: int
    circulations: dict
    fibers: dict

    def signed_value(self, request):
        representative, sign, edges = self.fibers[request]
        p = self.circulations[representative]
        return sign * sum(p.get(edge, 0) for edge in edges) % self.modulus


def _complete_circulation(graph, vertex, prescribed, modulus):
    remaining = set(graph.vertices) - {vertex}
    root = next(z for z in graph.vertices if z in remaining)
    parent = {root: None}
    order = [root]
    for z in order:
        for edge, sign in graph.stars[z]:
            a, b = graph.edges[edge]
            w = b if a == z else a
            if w in remaining and w not in parent:
                parent[w] = (edge, -sign, z)
                order.append(w)
    if len(order) != len(remaining):
        raise ValueError("the graph must stay connected after deleting the chosen vertex")
    values = {e: v % modulus for e, v in prescribed.items() if v % modulus}
    boundary = Counter()
    for e, v in values.items():
        a, b = graph.edges[e]
        boundary[a] += v
        boundary[b] -= v
    if boundary[vertex] % modulus:
        raise ValueError("prescribed star values must have zero boundary")
    for z in reversed(order[1:]):
        edge, sign, w = parent[z]
        value = -sign * boundary[z] % modulus
        if value:
            values[edge] = value
            boundary[w] -= sign * value
    return values


def simultaneous_corrections(data, graph, requests, modulus):
    """Construct Lemma hp:simultaneous for provided signed star requests.

    Keys are (edge orbit index, endpoint 0 or 1, letter fixed by that edge).
    Values are residues modulo modulus. On a graph as in the lemma, the
    fixed-letter star sums are the only compatibility conditions.
    """
    if type(modulus) is not int or modulus < 1 or graph.galois is not data.galois:
        raise ValueError("positive modulus and the same Galois action are required")
    pair_reps = {}
    for z in graph.vertices:
        i = z[0]
        for a in data.letters[i]:
            if (z, a) not in pair_reps:
                for g in data.galois.elements:
                    pair_reps.setdefault((graph.act(g, z), data.act(i, g, a)), (z, a))
    fibers = {}
    by_pair = {}
    for e, orbit in enumerate(graph.orbits):
        cosets = tuple(g for g, _ in data.galois.cosets(orbit.stabilizer))
        for side, z in enumerate((orbit.start, orbit.end)):
            i = z[0]
            sign = 1 - 2 * side
            for a in data.fixed(i, orbit.stabilizer):
                key = e, side, a
                rep = pair_reps[z, a]
                edges = tuple((e, g) for g in cosets if
                              (graph.act(g, z), data.act(i, g, a)) == rep)
                fibers[key] = (rep, sign, edges)
                by_pair.setdefault(rep, []).append(key)
    if requests.keys() != fibers.keys() or any(type(x) is not int for x in requests.values()):
        raise ValueError("provide an integer request for every fixed letter at both edge endpoints")
    circulations = {rep: {} for rep in pair_reps.values()}
    for rep, keys in by_pair.items():
        vertex, _ = rep
        prescribed = {}
        boundary = 0
        for key in keys:
            _, sign, edges = fibers[key]
            if not edges or set(edges) & prescribed.keys():
                raise ValueError("requests do not define disjoint nonempty star fibers")
            prescribed.update(dict.fromkeys(edges, 0))
            prescribed[edges[0]] = sign * requests[key]
            boundary += requests[key]
        if boundary % modulus:
            spare = next(((edge, sign) for edge, sign in graph.stars[vertex] if edge not in prescribed), None)
            if spare is None:
                raise ValueError("the fixed-letter star sums must vanish")
            edge, sign = spare
            prescribed[edge] = -sign * boundary
        circulations[rep] = _complete_circulation(graph, vertex, prescribed, modulus)
    return FacetCorrections(modulus, circulations, fibers)


def rational_facet_obstruction(galois, actions):
    """Return a facet with no Galois-fixed letter, if there is one."""
    for i, action in enumerate(actions):
        if not any(all(action[g][a] == a for g in galois.elements) for a in action[0]):
            return i
    return None


def _phase_graph(data, translations_only):
    galois = data.galois
    actions = [[{} for _ in galois.elements] for _ in range(5)]
    operations = {}
    for i in range(5):
        letters = data.letters[i]
        for h in galois.subgroups:
            representatives = {g: rep for rep, coset in galois.cosets(h) for g in coset}
            if translations_only:
                candidates = (tuple(data.facets[i].add(a, v) for a in letters) for v in data.fixed(i, h))
            else:
                candidates = permutations(letters)
            for values in candidates:
                op = dict(zip(letters, values))
                if any(op[data.act(i, g, a)] != data.act(i, g, op[a]) for g, a in product(h, letters)):
                    continue
                choice = h, values
                for g in sorted(set(representatives.values())):
                    z = choice, g
                    inverse = galois.inverse[g]
                    operations[i, z] = {a: data.act(i, g, op[data.act(i, inverse, a)]) for a in letters}
                    for t in galois.elements:
                        actions[i][t][z] = choice, representatives[galois.mul(t, g)]
    orbits = []
    for i, j in PAIRS:
        seen = set()
        for z, w in product(actions[i][0], actions[j][0]):
            if (z, w) in seen:
                continue
            images = [(actions[i][g][z], actions[j][g][w]) for g in galois.elements]
            seen.update(images)
            h = frozenset(g for g, value in enumerate(images) if value == (z, w))
            orbits.append(EdgeOrbit((i, z), (j, w), h))
    return EquivariantGraph(galois, actions, orbits), operations


def phase_graph_system(data, tables, *, translations_only=False):
    """Return the primal finite-group system dual to hp:main's graph test.

    For arbitrary tables an inconsistent system proves failure. Under
    the quadratic hypothesis a consistent system also proves cancellation.
    """
    if translations_only:
        data.require_abelian_facets()
    tables = data.color_tables(tables)
    graph, operations = _phase_graph(data, translations_only)
    system = ModularSystem(data.modulus)
    columns = {}

    def column(label, order):
        if label not in columns:
            columns[label] = system.add_unknown(label, order)
        return columns[label]

    for edge in graph.orbits:
        z, w, h = edge.start, edge.end, edge.stabilizer
        i, j = z[0], w[0]
        c = data.colors[h]
        a0, b0 = data.facets[i].zero, data.facets[j].zero
        pi, tau = operations[z], operations[w]

        def diff(a, b):
            return c.sub(tables[i, j, h, pi[a], tau[b]], tables[i, j, h, a, b])

        constant = diff(a0, b0)
        entries = {}
        for side, endpoint in enumerate((z, w)):
            site = endpoint[0]
            rep, g = graph.representatives[endpoint]
            source, target = graph.stabilizer(rep), graph.stabilizer(endpoint)
            group = data.colors[source]
            for k, (n, b) in enumerate(zip(group.moduli, group.basis())):
                col = column(("flow", rep, k), n)
                value = data.restriction(target, h, data.transport(g, source, b))
                entries[col] = tuple((1 - 2 * side) * x for x in value)
            for a in data.fixed(site, source):
                moved = data.act(site, g, a)
                value = diff(moved, b0) if side == 0 else diff(a0, moved)
                entries[column(("star", rep, a), system.modulus)] = c.sub(value, constant)
        for a, b in product(data.fixed(i, h), data.fixed(j, h)):
            defect = c.sub(c.sub(diff(a, b), diff(a, b0)), c.sub(diff(a0, b), constant))
            if defect != c.zero:
                entries[column(("local", edge, a, b), system.modulus)] = defect
        for k, order in enumerate(c.moduli):
            step = system.modulus // order
            system.add_row((edge, k), {col: step * x[k] for col, x in entries.items()}, step * constant[k])
    return system


def phase_graph_test(data, tables, *, translations_only=False):
    return phase_graph_system(data, tables, translations_only=translations_only).solve()
