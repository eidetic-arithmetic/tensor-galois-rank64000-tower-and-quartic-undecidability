"""Exact bounded permutation tests for conditional Fourier tables.

The split compiler enumerates rational alphabets and state permutations.
The lower-level API also accepts supplied fixed-state restrictions,
edge character pullbacks and auxiliary support implications for an
orbit graph. It does not enumerate nonsplit Galois sets or Brauer data.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm

from higher_phases import AbelianGroup
from phase_models import Cyclotomic, Model, compare_models


@dataclass(frozen=True)
class LocalPermutation:
    site: int
    size: int
    permutation: tuple

    def transitions(self, letters):
        """Return tuples (input letter, left state, output letter, right state)."""
        length = letters * self.size
        if (type(self.size) is not int or self.size < 1 or len(self.permutation) != length
                or set(self.permutation) != set(range(length))):
            raise ValueError("invalid local permutation")
        return tuple((*divmod(i, self.size), *divmod(j, self.size)) for i, j in enumerate(self.permutation))


def local_permutations(site, letters, bound):
    """Enumerate representatives modulo independent renamings of states."""
    if type(letters) is not int or type(bound) is not int or letters < 1 or bound < 1:
        raise ValueError("alphabets and size bounds must be positive")
    for size in range(1, bound + 1):
        length = letters * size
        renamings = tuple(tuple(a * size + p[x] for a in range(letters) for x in range(size))
                          for p in permutations(range(size)))
        seen = set()
        for mapping in permutations(range(length)):
            if mapping in seen:
                continue
            for left, right in product(renamings, repeat=2):
                seen.add(tuple(right[mapping[i]] for i in left))
            yield LocalPermutation(site, size, mapping)


def _weighted_components(field, variables, equations, forced_zero):
    """Solve two-term homogeneous equations a*x=b*y by exact ratios."""
    vertices = dict.fromkeys(variables)
    graph = {v: [] for v in vertices}
    killed = set(forced_zero)
    if not killed <= vertices.keys():
        raise ValueError("forced zero must name an existing variable")
    for u, a, v, b in equations:
        if u not in graph or v not in graph:
            raise ValueError("an equation uses an unknown variable")
        if a and b:
            graph[u].append((v, field.quo(a, b)))
            graph[v].append((u, field.quo(b, a)))
        elif a:
            killed.add(u)
        elif b:
            killed.add(v)
    covered = set()
    components = []
    for root in vertices:
        if root in covered:
            continue
        values = {root: field.one}
        queue = [root]
        consistent = True
        for u in queue:
            if u in killed:
                consistent = False
            for v, ratio in graph[u]:
                want = values[u] * ratio
                if v not in values:
                    values[v] = want
                    queue.append(v)
                elif values[v] != want:
                    consistent = False
        covered.update(values)
        components.append((values, consistent))
    return components


def largest_auxiliary_support(variables, equations, implications=(), *, forced_zero=()):
    """Maximal positive support of given rational auxiliary requirements.

    Equations are (u, a, v, b) meaning a*u=b*v with nonnegative
    rational a,b. Supply transport as equality equations and nesting
    as implications (upper_variable, lower_variable). Level-one
    variables may be fixed to one after this test when their only
    numeric equations equate them, as in cp:graph.
    """
    arithmetic = Cyclotomic(1)
    q = arithmetic.field
    converted = tuple((u, arithmetic.value(a), v, arithmetic.value(b)) for u, a, v, b in equations)
    if any(a < 0 or b < 0 for _, a, _, b in converted):
        raise ValueError("auxiliary coefficients must be nonnegative")
    components = _weighted_components(q, variables, converted, forced_zero)
    groups = {v: i for i, (values, _) in enumerate(components) for v in values}
    dead = {i for i, (_, ok) in enumerate(components) if not ok}
    reverse = defaultdict(set)
    for upper, lower in implications:
        reverse[groups[lower]].add(groups[upper])
    queue = list(dead)
    for i in queue:
        for j in reverse[i] - dead:
            dead.add(j)
            queue.append(j)
    return frozenset(v for v, i in groups.items() if i not in dead)


@dataclass(frozen=True)
class MatrixPair:
    left: tuple
    right: tuple


def edge_equations(left_transitions, right_transitions, matrix):
    for (a, x, b, y), (c, z, d, w) in product(left_transitions, right_transitions):
        yield (0, x, z), matrix[a][c], (1, y, w), matrix[b][d]


def edge_basis(arithmetic, left_size, right_size, left_transitions, right_transitions, matrix, *, active=None):
    """Basis of the paired edge equations, with optional allowed entries."""
    variables = tuple(product(range(2), range(left_size), range(right_size)))
    table = tuple(tuple(arithmetic.value(x) for x in row) for row in matrix)
    equations = edge_equations(tuple(left_transitions), tuple(right_transitions), table)
    forced_zero = () if active is None else set(variables) - set(active)
    components = _weighted_components(arithmetic.field, variables, equations, forced_zero)
    answer = []
    for values, consistent in components:
        if consistent:
            matrices = tuple(tuple(tuple(values.get((side, i, j), arithmetic.field.zero)
                                         for j in range(right_size)) for i in range(left_size)) for side in (0, 1))
            answer.append(MatrixPair(*matrices))
    return tuple(answer)


def project_basis(basis, left_source, right_source, left_target, right_target):
    """Read the transported top states by indexing in the local edge states."""
    ls, rs, lt, rt = map(tuple, (left_source, right_source, left_target, right_target))
    return tuple(MatrixPair(tuple(tuple(p.left[x][y] for y in rs) for x in ls),
                            tuple(tuple(p.right[x][y] for y in rt) for x in lt)) for p in basis)


@dataclass(frozen=True)
class VertexData:
    site: int
    size: int
    group: AbelianGroup


@dataclass(frozen=True)
class EdgeData:
    """One edge variant: top-state matrices and the signed local characters.

    The matrices already include transport to the representative endpoints
    and projection to top-fixed states. Character tuples are evaluated in
    the respective VertexData groups.
    """

    matrices: tuple
    source_character: tuple
    target_character: tuple


@dataclass(frozen=True)
class LevelResult:
    passes: bool
    maps: dict | None = None
    shifts: dict | None = None
    graph: object | None = None
    values: tuple | None = None
    preliminary: tuple | None = None


def _twins(model):
    groups = {}
    for label, ws in model.weights.items():
        classes = {}
        for x in range(len(ws)):
            signature = tuple(tuple(matrix[x]) if a == label else tuple(row[x] for row in matrix)
                              for (a, b, _), matrix in model.matrices.items() if label in (a, b))
            classes.setdefault(signature, []).append(x)
        groups[label] = tuple(classes.values())
    return groups


def _matching(neighbors):
    matched = {}

    def grow(x, visited):
        for y in neighbors[x]:
            if y in visited:
                continue
            visited.add(y)
            if y not in matched or grow(matched[y], visited):
                matched[y] = x
                return True
        return False

    for x in neighbors:
        if not grow(x, set()):
            raise AssertionError("projected regular bipartite graph lacked a perfect matching")
    return {x: y for y, x in matched.items()}


def compare_level(arithmetic, vertices, edges, *, witness=False):
    """Solve cp:universal on supplied finite labels and edge bases."""
    types = {v: data.site for v, data in vertices.items()}
    colors = {v: tuple(data.group.elements()) for v, data in vertices.items()}
    if any(d.size < 1 or arithmetic.order % d.group.exponent for d in vertices.values()):
        raise ValueError("positive fixed-state counts and compatible local character groups required")
    weights = {v: (Fraction(1, len(colors[v])),) * (d.size * len(colors[v])) for v, d in vertices.items()}
    left, right = {}, {}
    for (a, b, name), edge in edges.items():
        u, v = vertices[a], vertices[b]
        if u.site >= v.site or not u.group.contains(edge.source_character) or not v.group.contains(edge.target_character):
            raise ValueError("edge types or character coordinates are invalid")
        wa = tuple(arithmetic.roots[u.group.pair(edge.source_character, c, arithmetic.order)] for c in colors[a])
        wb = tuple(arithmetic.roots[v.group.pair(edge.target_character, c, arithmetic.order)] for c in colors[b])
        for k, pair in enumerate(edge.matrices):
            for out, matrix in ((left, pair.left), (right, pair.right)):
                if len(matrix) != u.size or any(len(row) != v.size for row in matrix):
                    raise ValueError("basis matrices must be on the top-fixed states")
                out[a, b, (name, k)] = tuple(tuple(arithmetic.value(x) * ra * rb for x in row for rb in wb)
                                             for row in matrix for ra in wa)
    models = Model(arithmetic, types, weights, left), Model(arithmetic, types, weights, right)
    verdict = compare_models(*models, witness=witness)
    if not verdict.equivalent:
        return LevelResult(False, graph=verdict.graph, values=verdict.values)
    source, target = map(_twins, models)
    maps, shifts = {}, {}
    for v, data in vertices.items():
        neighbors = defaultdict(dict)
        palette = colors[v]
        for i, xs in enumerate(source[v]):
            ys = target[v][verdict.isomorphism[v, i]]
            for sx, ty in zip(xs, ys, strict=True):
                x, u = divmod(sx, len(palette))
                y, w = divmod(ty, len(palette))
                neighbors[x].setdefault(y, data.group.sub(palette[w], palette[u]))
        permutation = _matching(neighbors)
        maps[v] = tuple(permutation[x] for x in range(data.size))
        shifts[v] = tuple(neighbors[x][permutation[x]] for x in range(data.size))
    return LevelResult(True, maps, shifts)


def verify_shifts(arithmetic, vertices, edges, result):
    """Direct verification of the basis equations in cp:universal-shift."""
    if not result.passes or set(result.maps) != set(vertices) or set(result.shifts) != set(vertices):
        return False
    for v, data in vertices.items():
        if (sorted(result.maps[v]) != list(range(data.size)) or len(result.shifts[v]) != data.size
                or not all(data.group.contains(d) for d in result.shifts[v])):
            return False
    m = arithmetic.order
    for (a, b, _), edge in edges.items():
        for x, y in product(range(vertices[a].size), range(vertices[b].size)):
            phase = vertices[a].group.pair(edge.source_character, result.shifts[a][x], m)
            phase += vertices[b].group.pair(edge.target_character, result.shifts[b][y], m)
            for matrices in edge.matrices:
                mapped = matrices.right[result.maps[a][x]][result.maps[b][y]]
                if arithmetic.value(matrices.left[x][y]) != arithmetic.roots[phase % m] * arithmetic.value(mapped):
                    return False
    return True


def evaluate_level(arithmetic, vertices, edges, graph):
    """Evaluate a graph directly, imposing character balance before summing."""
    field = arithmetic.field
    types = tuple(vertices[a] for a in graph.labels)
    flow = [data.group.zero for data in types]
    matrices = []
    for i, j, (name, basis_index) in graph.edges:
        if not 0 <= i < len(types) or not 0 <= j < len(types) or types[i].site >= types[j].site:
            raise ValueError("edge is not between increasing types")
        specification = edges[graph.labels[i], graph.labels[j], name]
        flow[i] = types[i].group.add(flow[i], specification.source_character)
        flow[j] = types[j].group.add(flow[j], specification.target_character)
        pair = specification.matrices[basis_index]
        matrices.append((i, j, pair.left, pair.right))
    if any(data.group.zero != v for data, v in zip(types, flow)):
        return field.zero, field.zero
    totals = [field.zero, field.zero]
    for values in product(*(range(data.size) for data in types)):
        left = right = field.one
        for i, j, a, b in matrices:
            left *= arithmetic.value(a[values[i]][values[j]])
            right *= arithmetic.value(b[values[i]][values[j]])
        totals[0] += left
        totals[1] += right
    return tuple(totals)


def split_data(alphabet_sizes, colors, tables, bound, *, modulus=None, labels=None):
    """Compile the split bounded test, or return its preliminary obstruction.

    Provide all ten pairs i<j and every character of the given abelian
    color group, keyed by (i, j, character_tuple). Each value is the
    input-letter matrix. Entries are exact rationals, cyclotomic elements,
    or {root_exponent: rational_coefficient}. Trivial-character entries
    give the positive constant geometric list size.

    Pass selected LocalPermutation labels to build a smaller restriction
    for diagnostics. The full level enumerates every label of size <= bound.
    """
    sizes = tuple(alphabet_sizes)
    if len(sizes) != 5 or any(type(n) is not int or n < 1 for n in sizes) or type(bound) is not int or bound < 1:
        raise ValueError("five nonempty alphabets and a positive size bound required")
    m = lcm(2, colors.exponent) if modulus is None else modulus
    if type(m) is not int or m < 2 or m % colors.exponent:
        raise ValueError("the cyclotomic order must kill the color group")
    arithmetic = Cyclotomic(m)
    field = arithmetic.field
    chars = tuple(colors.elements())
    pairs = tuple(combinations(range(5), 2))
    expected = {(i, j, chi) for i, j in pairs for chi in chars}
    if tables.keys() != expected:
        raise ValueError("provide every pair and character table")
    known = {}
    for (i, j, chi), entries in tables.items():
        matrix = tuple(tuple(arithmetic.value(t) for t in row) for row in entries)
        if len(matrix) != sizes[i] or any(len(row) != sizes[j] for row in matrix):
            raise ValueError("a Fourier table has the wrong dimensions")
        if chi == colors.zero:
            size = matrix[0][0]
            as_rational = field.to_sympy(size)
            if not as_rational.is_Rational or as_rational <= 0 or any(t != size for row in matrix for t in row):
                raise ValueError("the split trivial Fourier table must be positive constant")
        elif not any(t for row in matrix for t in row):
            return LevelResult(False, preliminary=(i, j, chi))
        known[i, j, chi] = matrix
    if labels is None:
        labels = tuple(v for i, n in enumerate(sizes) for v in local_permutations(i, n, bound))
    else:
        labels = tuple(dict.fromkeys(labels))
        if any(not 0 <= v.site < 5 or not 1 <= v.size <= bound for v in labels):
            raise ValueError("diagnostic vertex label exceeds the given scope")
    transitions = {v: v.transitions(sizes[v.site]) for v in labels}
    vertices = {v: VertexData(v.site, v.size, colors) for v in labels}
    edges = {}
    by_permutation = {}
    for a, b in product(labels, repeat=2):
        if a.site >= b.site:
            continue
        for chi in chars:
            matrix = known[a.site, b.site, chi]
            key = a.size, b.size, a.permutation, b.permutation, matrix
            if key not in by_permutation:
                by_permutation[key] = edge_basis(arithmetic, a.size, b.size, transitions[a], transitions[b], matrix)
            basis = by_permutation[key]
            edges[a, b, chi] = EdgeData(basis, chi, colors.sub(colors.zero, chi))
    return arithmetic, vertices, edges


def split_level(alphabet_sizes, colors, tables, bound, *, modulus=None, witness=False, labels=None):
    """Decide one bounded level for split rational alphabets."""
    data = split_data(alphabet_sizes, colors, tables, bound, modulus=modulus, labels=labels)
    return data if isinstance(data, LevelResult) else compare_level(*data, witness=witness)
