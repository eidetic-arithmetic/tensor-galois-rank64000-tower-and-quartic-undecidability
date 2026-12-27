"""Exact weighted multigraph models and the arbitrary-phase compiler.

Vertex labels have types. An edge kind is local to its ordered pair of
vertex labels. Unlisted edge kinds have weight zero. Graph edges are
oriented from smaller to larger type and can occur with multiplicity.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod

import sympy as sp

from higher_phases import AbelianGroup


def _fraction(value):
    if isinstance(value, (int, Fraction, sp.Rational)):
        return Fraction(value)
    raise ValueError("vertex weights and multiplicities must be exact rationals")


class Cyclotomic:
    def __init__(self, order):
        if type(order) is not int or order < 1:
            raise ValueError("positive cyclotomic order required")
        self.order = order
        self.field = sp.QQ if order <= 2 else sp.QQ.cyclotomic_field(order)
        root = self.field.one if order == 1 else (-self.field.one if order == 2 else self.field.unit)
        self.roots = tuple(root**i for i in range(order))

    def value(self, item):
        if isinstance(item, dict):
            return sum((self.field.convert(_fraction(c)) * self.roots[p % self.order]
                        for p, c in item.items()), self.field.zero)
        if isinstance(item, (float, complex)) or isinstance(item, sp.Basic) and item.has(sp.Float):
            raise ValueError("edge weights must be exact")
        return self.field.convert(item)


@dataclass(frozen=True)
class Graph:
    labels: tuple
    edges: tuple = ()


class Model:
    """Weights are ordered arrays per vertex label and edge kind.

    A cyclotomic entry may be given as an exact field element or as
    {exponent: rational_coefficient} in the specified primitive root.
    """

    def __init__(self, arithmetic, types, weights, matrices):
        self.arithmetic = arithmetic
        self.types = dict(types)
        if self.types.keys() != weights.keys():
            raise ValueError("every vertex label needs a weight list")
        self.weights = {label: tuple(map(_fraction, ws)) for label, ws in weights.items()}
        if any(w <= 0 for ws in self.weights.values() for w in ws):
            raise ValueError("vertex state weights must be positive")
        self.matrices = {}
        for (source, target, kind), matrix in matrices.items():
            if source not in self.types or target not in self.types or self.types[source] >= self.types[target]:
                raise ValueError("edge matrices must be oriented between increasing types")
            converted = tuple(tuple(arithmetic.value(x) for x in row) for row in matrix)
            if (len(converted) != len(self.weights[source])
                    or any(len(row) != len(self.weights[target]) for row in converted)):
                raise ValueError("edge matrix shape does not match its labels")
            self.matrices[source, target, kind] = converted

    def entry(self, key, x, y):
        matrix = self.matrices.get(key)
        return self.arithmetic.field.zero if matrix is None else matrix[x][y]

    def evaluate(self, graph):
        field = self.arithmetic.field
        labels = graph.labels
        if any(label not in self.types for label in labels):
            raise ValueError("unknown vertex label")
        edges = Counter(graph.edges)
        for u, v, _ in edges:
            if not (0 <= u < len(labels) and 0 <= v < len(labels)
                    and self.types[labels[u]] < self.types[labels[v]]):
                raise ValueError("edges must join increasing types")
        weights = tuple(tuple(field.convert(w) for w in self.weights[label]) for label in labels)
        value = field.zero
        for match in product(*(range(len(ws)) for ws in weights)):
            phase = field.one
            for (u, v, kind), multiplicity in edges.items():
                phase *= self.entry((labels[u], labels[v], kind), match[u], match[v])**multiplicity
                if not phase:
                    break
            if phase:
                value += phase * prod((ws[x] for ws, x in zip(weights, match)), start=field.one)
        return value

    def reduced(self):
        """Merge twins simultaneously, summing their rational weights."""
        # Within a twin class every neighbor sees identical entries.
        # Keeping one representative therefore preserves distinctions.
        classes = {}
        for label, weights in self.weights.items():
            groups = {}
            for x in range(len(weights)):
                signature = tuple((tuple(matrix[x]) if source == label else tuple(row[x] for row in matrix))
                                  for (source, target, _), matrix in self.matrices.items()
                                  if label in (source, target))
                groups.setdefault(signature, []).append(x)
            classes[label] = tuple(groups.values())
        weights = {label: tuple(sum(self.weights[label][x] for x in group) for group in groups)
                   for label, groups in classes.items()}
        matrices = {(a, b, kind): tuple(tuple(matrix[x[0]][y[0]] for y in classes[b]) for x in classes[a])
                    for (a, b, kind), matrix in self.matrices.items()}
        return Model(self.arithmetic, self.types, weights, matrices)


@dataclass(frozen=True)
class Comparison:
    equivalent: bool
    isomorphism: dict | None = None
    graph: Graph | None = None
    values: tuple | None = None
    vertex_bound: int | None = None
    parallel_bound: int | None = None


def _catalog(left, right):
    if left.types != right.types or left.arithmetic.order != right.arithmetic.order:
        raise ValueError("models need the same labels, types and cyclotomic order")
    pairs = {}
    for a, b, kind in dict.fromkeys((*left.matrices, *right.matrices)):
        pairs.setdefault((a, b), []).append(kind)
    return pairs


def _entry_vector(model, kinds, a, b, x, y):
    return tuple(model.entry((a, b, kind), x, y) for kind in kinds.get((a, b), ()))


def _matching_isomorphisms(left, right, catalog, *, weighted):
    if any(len(left.weights[a]) != len(right.weights[a]) for a in left.types):
        return
    points = tuple((a, x) for a in left.types for x in range(len(left.weights[a])))

    def signature(model, a, x):
        values = []
        for b in model.types:
            if model.types[b] == model.types[a]:
                continue
            if model.types[a] < model.types[b]:
                vectors = [_entry_vector(model, catalog, a, b, x, y) for y in range(len(model.weights[b]))]
            else:
                vectors = [_entry_vector(model, catalog, b, a, y, x) for y in range(len(model.weights[b]))]
            values.append(Counter(zip(vectors, model.weights[b])) if weighted else Counter(vectors))
        return values

    right_signatures = {(a, x): signature(right, a, x) for a, x in points}
    candidates = {}
    for a, x in points:
        sig = signature(left, a, x)
        candidates[a, x] = tuple(y for y in range(len(right.weights[a]))
                                 if (not weighted or left.weights[a][x] == right.weights[a][y])
                                 and sig == right_signatures[a, y])
    ordered = tuple(sorted(points, key=lambda p: len(candidates[p])))
    if not ordered:
        yield {}
        return
    match = {}
    used = {a: set() for a in left.types}
    choices = [iter(candidates[ordered[0]])]
    while choices:
        k = len(choices) - 1
        a, x = ordered[k]
        key = a, x
        if key in match:
            used[a].remove(match.pop(key))
        for y in choices[-1]:
            if y in used[a]:
                continue
            ok = True
            for (b, u), v in match.items():
                if left.types[a] < left.types[b]:
                    ok &= _entry_vector(left, catalog, a, b, x, u) == _entry_vector(right, catalog, a, b, y, v)
                elif left.types[b] < left.types[a]:
                    ok &= _entry_vector(left, catalog, b, a, u, x) == _entry_vector(right, catalog, b, a, v, y)
                if not ok:
                    break
            if ok:
                used[a].add(y)
                match[key] = y
                if k + 1 == len(ordered):
                    yield dict(match)
                else:
                    choices.append(iter(candidates[ordered[k + 1]]))
                break
        else:
            choices.pop()


def _indicator(field, chosen, vectors):
    """Sparse interpolation polynomial, with one exponent per edge kind."""
    width = len(chosen)
    polynomial = {(0,) * width: field.one}
    for other in vectors:
        if other == chosen:
            continue
        i = next(j for j in range(width) if chosen[j] != other[j])
        divisor = chosen[i] - other[i]
        next_poly = {}
        for powers, coefficient in polynomial.items():
            factor = field.quo(coefficient, divisor)
            next_poly[powers] = next_poly.get(powers, field.zero) - other[i] * factor
            moved = (*powers[:i], powers[i] + 1, *powers[i + 1:])
            next_poly[moved] = next_poly.get(moved, field.zero) + factor
        polynomial = {powers: coefficient for powers, coefficient in next_poly.items() if coefficient}
    return polynomial


def _weight_vectors(source, target, catalog, points):
    return Counter(tuple(target.weights[a][p[a, x]] for a, x in points)
                   for p in _matching_isomorphisms(source, target, catalog, weighted=False))


def _choose_repetitions(left, right, catalog, points):
    if len(points) != sum(map(len, right.weights.values())):
        return (1,) * len(points), len(points)
    a = _weight_vectors(left, left, catalog, points)
    b = _weight_vectors(left, right, catalog, points)
    if not b:
        return (1,) * len(points), len(points)
    limits = tuple(len(set((*left.weights[label], *right.weights[label]))) for label, _ in points)
    difference = {w: a[w] - b[w] for w in a.keys() | b.keys() if a[w] != b[w]}
    for repetitions in product(*(range(1, n + 1) for n in limits)):
        if sum(c * prod(x**e for x, e in zip(w, repetitions)) for w, c in difference.items()):
            return repetitions, sum(limits)
    raise AssertionError("weighted moments did not separate distinct matching weight vectors")


def _distinguishing_graph(left, right, catalog):
    # If state counts differ, choose a side which cannot inject.
    reverse = any(len(left.weights[a]) < len(right.weights[a]) for a in left.types)
    source, other = (right, left) if reverse else (left, right)
    points = tuple((a, x) for a in source.types for x in range(len(source.weights[a])))
    if any(len(source.weights[a]) > len(other.weights[a]) for a in source.types):
        repetitions, vertex_bound = (1,) * len(points), len(points)
    else:
        repetitions, vertex_bound = _choose_repetitions(source, other, catalog, points)
    vertices = tuple(v for v, n in zip(points, repetitions) for _ in range(n))
    choices = []
    parallel_bound = 0
    positions = {}
    for (a, b), kinds in catalog.items():
        positions[a, b] = {
            _entry_vector(model, catalog, a, b, x, y)
            for model in (left, right)
            for x, y in product(range(len(model.weights[a])), range(len(model.weights[b])))
        }
    for i, j in combinations(range(len(vertices)), 2):
        a, x = vertices[i]
        b, y = vertices[j]
        if source.types[b] < source.types[a]:
            a, x, b, y, i, j = b, y, a, x, j, i
        if (a, b) not in catalog:
            continue
        kinds = catalog[a, b]
        values = positions[a, b]
        goal = _entry_vector(source, catalog, a, b, x, y)
        indicator = _indicator(source.arithmetic.field, goal, values)
        parallel_bound = max(parallel_bound, len(values) - 1)
        choices.append(tuple(tuple((i, j, kind) for kind, n in zip(kinds, powers) for _ in range(n))
                             for powers in indicator))
    labels = tuple(a for a, _ in vertices)
    for factors in product(*choices):
        graph = Graph(labels, tuple(edge for group in factors for edge in group))
        values = left.evaluate(graph), right.evaluate(graph)
        if values[0] != values[1]:
            return graph, values, vertex_bound, parallel_bound
    raise AssertionError("interpolation did not produce a distinguishing graph")


def compare_models(left, right, *, witness=False):
    """Test observational equivalence, optionally extracting a bounded multigraph.

    The isomorphism uses reduced state indices. The witness uses the
    original labels and kinds. Its vertex and per-pair parallel bounds
    come from the interpolation, with no unbounded graph search.
    """
    catalog = _catalog(left, right)
    left = left.reduced()
    right = right.reduced()
    iso = next(_matching_isomorphisms(left, right, catalog, weighted=True), None)
    if iso is not None:
        return Comparison(True, isomorphism=iso)
    if not witness:
        return Comparison(False)
    graph, values, vertices, parallel = _distinguishing_graph(left, right, catalog)
    return Comparison(False, graph=graph, values=values, vertex_bound=vertices, parallel_bound=parallel)


@dataclass(frozen=True)
class State:
    counts: tuple
    incident: tuple


@dataclass(frozen=True)
class Transition:
    source: State
    target: State
    letters: tuple


@dataclass(frozen=True)
class LocalVertex:
    """One proposed vertex label, with masks and rational multiplicities.

    Each counts vector follows product(data.letters[site], repeat=2).
    Each subgroup mask is a dict from Transition to multiplicity.
    Top-mask entries may be zero; proper-mask entries must be positive.
    """

    site: int
    stabilizer: frozenset
    anchor: tuple
    masks: dict


@dataclass(frozen=True)
class GeometricEdge:
    coset: int
    left_coset: int
    right_coset: int
    stabilizer: frozenset
    character: tuple


@dataclass(frozen=True)
class EdgeVariant:
    """An edge orbit G/J joining the specified cosets, with a local character."""

    left_coset: int
    right_coset: int
    stabilizer: frozenset
    character: tuple

    def geometric_edges(self, data, left, right):
        return tuple((e.left_coset, e.right_coset) for e in self.geometric_orbit(data, left, right))

    def geometric_orbit(self, data, left, right, *, modulus=None):
        """List the individual geometric edges, including their transported characters."""
        galois = data.galois
        j = self.stabilizer
        source = data.colors[j]
        m = data.modulus if modulus is None else modulus
        if type(m) is not int or m < 2 or m % source.exponent or not source.contains(self.character):
            raise ValueError("provide a valid local character and compatible modulus")
        lcosets = {g: rep for rep, coset in galois.cosets(left.stabilizer) for g in coset}
        rcosets = {g: rep for rep, coset in galois.cosets(right.stabilizer) for g in coset}
        result = []
        for g, _ in galois.cosets(j):
            h = galois.conjugate(g, j)
            target = data.colors[h]
            character = []
            for n, b in zip(target.moduli, target.basis()):
                phase = source.pair(self.character, data.transport(galois.inverse[g], h, b), m)
                step = m // n
                if m % n or phase % step:
                    raise ValueError("edge character does not transport into the target dual")
                character.append(phase // step)
            result.append(GeometricEdge(g, lcosets[galois.mul(g, self.left_coset)],
                                        rcosets[galois.mul(g, self.right_coset)], h, tuple(character)))
        return tuple(result)


def edge_variants(data, left, right):
    """Enumerate all endpoint cosets, smaller subgroups and local characters."""
    if not left.site < right.site:
        raise ValueError("edge variants must go from smaller to larger site")
    galois = data.galois
    for (g, _), (h, _) in product(galois.cosets(left.stabilizer), galois.cosets(right.stabilizer)):
        bound = galois.conjugate(g, left.stabilizer) & galois.conjugate(h, right.stabilizer)
        for j in galois.subgroups:
            if j <= bound:
                for chi in data.colors[j].elements():
                    yield EdgeVariant(g, h, j, chi)


def _multiplicity_rows(letters, transitions, equalities):
    letters = tuple(letters)
    if not letters or len(set(letters)) != len(letters):
        raise ValueError("the local alphabet must be nonempty with distinct letters")
    if any(a not in letters or b not in letters for a, b in (t.letters for t in transitions)):
        raise ValueError("transition letters must be in the local alphabet")
    rows = []
    for attribute, side in (("source", 0), ("target", 1)):
        for state in dict.fromkeys(getattr(t, attribute) for t in transitions):
            rows.extend([int(getattr(t, attribute) == state) *
                         (int(t.letters[side] == a) - int(t.letters[side] == letters[0])) for t in transitions]
                        for a in letters[1:])
    for a, b in equalities:
        if a not in transitions or b not in transitions:
            raise ValueError("an invariance equality mentions a transition outside the mask")
        rows.append([int(t == a) - int(t == b) for t in transitions])
    return rows


def multiplicity_rays(letters, transitions, *, equalities=()):
    """Enumerate integral extreme rays of the prescribed nonnegative cone.

    Equalities can equate multiplicities of transitions transported by
    a normalizer. Zero entries in a returned ray retain their mask keys.
    """
    transitions = tuple(dict.fromkeys(transitions))
    rows = _multiplicity_rows(letters, transitions, equalities)
    for size in range(1, min(len(transitions), len(rows) + 1) + 1):
        for support in combinations(range(len(transitions)), size):
            matrix = sp.Matrix(len(rows), size, [row[j] for row in rows for j in support])
            kernel = matrix.nullspace()
            if len(kernel) != 1 or any(not x for x in kernel[0]):
                continue
            ray = tuple(kernel[0] * sp.sign(kernel[0][0]))
            if any(x <= 0 for x in ray):
                continue
            scale = lcm(*(int(x.q) for x in ray))
            values = [int(x * scale) for x in ray]
            divisor = gcd(*values)
            sparse = dict(zip(support, (x // divisor for x in values)))
            yield {t: sparse.get(i, 0) for i, t in enumerate(transitions)}


def positive_multiplicities(letters, transitions, *, equalities=()):
    """Return one strictly positive mask solution, or None."""
    ts = tuple(dict.fromkeys(transitions))
    total = Counter()
    for ray in multiplicity_rays(letters, ts, equalities=equalities):
        total.update(ray)
        if ts and all(total[t] > 0 for t in ts):
            return dict(total)
    return None


def _moved_pair(data, i, g, a):
    return tuple(data.act(i, g, x) for x in a)


def _moved_state(data, i, g, state, pairs):
    g_inverse = data.galois.inverse[g]
    positions = {a: j for j, a in enumerate(pairs)}
    counts = tuple(state.counts[positions[_moved_pair(data, i, g_inverse, a)]] for a in pairs)
    return State(counts, _moved_pair(data, i, g, state.incident))


def _moved_transition(data, i, g, t, pairs):
    return Transition(_moved_state(data, i, g, t.source, pairs),
                      _moved_state(data, i, g, t.target, pairs),
                      _moved_pair(data, i, g, t.letters))


def _validate_vertex(data, vertex, modulus, pairs):
    i, h = vertex.site, vertex.stabilizer
    if not 0 <= i < 5 or h not in data.galois.subgroups:
        raise ValueError("vertex needs a site and a local subgroup")
    subgroups = [j for j in data.galois.subgroups if j <= h]
    if vertex.masks.keys() != set(subgroups) or vertex.anchor not in tuple(product(data.fixed(i, h), repeat=2)):
        raise ValueError("provide all lower subgroup masks and a fixed anchor")
    counts = {}
    for j in subgroups:
        mask = vertex.masks[j]
        fixed = set(product(data.fixed(i, j), repeat=2))
        if not mask:
            raise ValueError("transition masks must be nonempty")
        for t, raw in mask.items():
            value = _fraction(raw)
            if t.letters not in fixed or value < 0 or (j != h and not value):
                raise ValueError("invalid transition or multiplicity in its subgroup mask")
            for state in (t.source, t.target):
                if (state.incident not in fixed or len(state.counts) != len(pairs)
                        or any(type(x) is not int or not 0 <= x < modulus or (p not in fixed and x)
                               for p, x in zip(pairs, state.counts))):
                    raise ValueError("state must be supported on subgroup-fixed pairs")
        for g in h:
            target = data.galois.conjugate(g, j)
            if {_moved_transition(data, i, g, t, pairs): w for t, w in mask.items()} != vertex.masks[target]:
                raise ValueError("mask multiplicities must respect transport")
        if any(not mask.keys() <= vertex.masks[k].keys() for k in subgroups if k <= j):
            raise ValueError("transition masks must nest on restriction")
        left, right = Counter(), Counter()
        letters = data.fixed(i, j)
        lower = tuple(mask)
        weights = tuple(_fraction(mask[t]) for t in lower)
        if not any(weights) or any(sum(c * w for c, w in zip(row, weights))
                                   for row in _multiplicity_rows(letters, lower, ())):
            raise ValueError("the local multiplicities must satisfy both degree equations")
        for t, weight in zip(lower, weights):
            if t.letters[0] == letters[0] and weight:
                left[t.source] += weight
            if t.letters[1] == letters[0] and weight:
                right[t.target] += weight
        counts[j] = left, right
    return counts[h]


def vertex_labels_from_masks(data, site, stabilizer, anchor, masks, *, modulus=None):
    """Produce all top-ray labels for one supplied family of transition masks.

    Proper subgroup masks get a positive normalizer-invariant solution.
    An infeasible mask family yields no labels.
    """
    m = data.modulus if modulus is None else modulus
    group = data.galois
    if type(m) is not int or m < 2 or not 0 <= site < 5 or stabilizer not in group.subgroups:
        raise ValueError("provide a valid phase modulus, type, and stabilizer")
    pairs = tuple(product(data.letters[site], repeat=2))
    subsets = tuple(j for j in group.subgroups if j <= stabilizer)
    transitions = {j: tuple(dict.fromkeys(ts)) for j, ts in masks.items()}
    if set(transitions) != set(subsets):
        raise ValueError("provide a transition mask for every subgroup of the stabilizer")
    supports = {j: set(ts) for j, ts in transitions.items()}
    proper = {}
    for j in subsets:
        if not supports[j] or any(not supports[j] <= supports[k] for k in subsets if k <= j):
            raise ValueError("masks must be nonempty and nest on restriction")
        if j == stabilizer or j in proper:
            continue
        equalities = tuple((t, _moved_transition(data, site, g, t, pairs))
                           for g in stabilizer if group.conjugate(g, j) == j for t in transitions[j])
        weights = positive_multiplicities(data.fixed(site, j), transitions[j], equalities=equalities)
        if weights is None:
            return
        for g in stabilizer:
            moved = group.conjugate(g, j)
            values = {_moved_transition(data, site, g, t, pairs): w for t, w in weights.items()}
            if values.keys() != supports[moved]:
                raise ValueError("mask supports must respect transport")
            proper[moved] = values
    rays = tuple(multiplicity_rays(data.fixed(site, stabilizer), transitions[stabilizer]))
    if {t for ray in rays for t, n in ray.items() if n} != supports[stabilizer]:
        return
    for ray in rays:
        vertex = LocalVertex(site, stabilizer, anchor, {**proper, stabilizer: ray})
        _validate_vertex(data, vertex, m, pairs)
        yield vertex


@dataclass(frozen=True)
class _EdgeRule:
    allowed: bool
    left_vector: tuple
    right_vector: tuple
    constant: int
    phases: tuple


@dataclass(frozen=True)
class CompiledModels:
    left: Model
    right: Model
    rules: dict
    groups: dict
    weights: tuple

    def direct(self, graph):
        """Evaluate using the local congruences and the unsigned state weights."""
        arithmetic = self.left.arithmetic
        m = arithmetic.order
        endpoint_values = [[0] * len(self.groups[key].moduli) for key in graph.labels]
        edges = []
        for u, v, kind in graph.edges:
            rule = self.rules.get((graph.labels[u], graph.labels[v], kind))
            if rule is None or not rule.allowed:
                return arithmetic.field.zero, arithmetic.field.zero
            for i, vector in ((u, rule.left_vector), (v, rule.right_vector)):
                endpoint_values[i] = [a + b for a, b in zip(endpoint_values[i], vector)]
            edges.append((u, v, rule))
        if any(any(x % n for x, n in zip(values, self.groups[key].moduli))
               for key, values in zip(graph.labels, endpoint_values)):
            return arithmetic.field.zero, arithmetic.field.zero
        result = []
        for side in (0, 1):
            total = arithmetic.field.zero
            weights = tuple(tuple(self.weights[side][key].values()) for key in graph.labels)
            for xs in product(*(range(len(w)) for w in weights)):
                phase = sum(rule.phases[side][xs[u]][xs[v]] + side * rule.constant for u, v, rule in edges)
                total += arithmetic.roots[phase % m] * arithmetic.field.convert(prod(w[x] for w, x in zip(weights, xs)))
            result.append(total)
        return tuple(result)


def _compile_edge(data, tables, modulus, vertex, pairs, vertex_weights, key, variant):
    a, b, _ = key
    left, right = vertex[a], vertex[b]
    i, j = left.site, right.site
    g, h, subgroup, chi = variant.left_coset, variant.right_coset, variant.stabilizer, variant.character
    group = data.galois
    if g not in group.elements or h not in group.elements or subgroup not in group.subgroups:
        raise ValueError("unknown edge subgroup or endpoint coset")
    lgroup = group.conjugate(g, left.stabilizer)
    rgroup = group.conjugate(h, right.stabilizer)
    if not subgroup <= lgroup & rgroup or not data.colors[subgroup].contains(chi):
        raise ValueError("edge stabilizer must fix both cosets and carry its character")
    color_group = data.colors[subgroup]
    anchor_l = _moved_pair(data, i, g, left.anchor)
    anchor_r = _moved_pair(data, j, h, right.anchor)

    def difference(p, q):
        before = tables[i, j, subgroup, p[0], q[0]]
        after = tables[i, j, subgroup, p[1], q[1]]
        return color_group.pair(chi, color_group.sub(before, after), modulus)

    constant = difference(anchor_l, anchor_r)
    pl = {p: difference(p, anchor_r) - constant for p in product(data.fixed(i, subgroup), repeat=2)}
    pr = {q: difference(anchor_l, q) - constant for q in product(data.fixed(j, subgroup), repeat=2)}
    kernel = {(p, q): difference(p, q) - constant - u - v for (p, u), (q, v) in product(pl.items(), pr.items())}
    lpos = {p: k for k, p in enumerate(pairs[i])}
    rpos = {p: k for k, p in enumerate(pairs[j])}

    def mixed(x, y):
        return sum(x.counts[lpos[p]] * kernel[p, y.incident] for p in pl)

    def local(x, p, position):
        return sum(x.counts[position[q]] * value for q, value in p.items())

    def top_state(s, axis):
        return _moved_state(data, i, g, s, pairs[i]) if axis == 0 else _moved_state(data, j, h, s, pairs[j])

    def portable_transitions(v, move, old_subgroup):
        return tuple(_moved_transition(data, v.site, move, t, pairs[v.site]) for t in v.masks[old_subgroup])

    lmask = portable_transitions(left, g, group.conjugate(group.inverse[g], subgroup))
    rmask = portable_transitions(right, h, group.conjugate(group.inverse[h], subgroup))
    allowed = all((kernel[l.letters, r.letters] - mixed(l.target, r.target) + mixed(l.source, r.source)) % modulus == 0
                  for l, r in product(lmask, rmask))

    def incidence(v, move, target, sign, p, position):
        c = data.colors[v.stabilizer]
        character = []
        for n, basis in zip(c.moduli, c.basis()):
            restricted = data.restriction(target, subgroup, data.transport(move, v.stabilizer, basis))
            value = color_group.pair(chi, restricted, modulus)
            step = modulus // n
            if value % step:
                raise ValueError("restricted edge character does not respect the local generator order")
            character.append(sign * (value // step) % n)
        residuals = tuple((p[t.letters] - local(t.target, p, position) + local(t.source, p, position)) % modulus
                          for t in portable_transitions(v, move, v.stabilizer))
        return (*character, *residuals)

    left_vector = incidence(left, g, lgroup, 1, pl, lpos)
    right_vector = incidence(right, h, rgroup, -1, pr, rpos)
    phases = []
    for weights in vertex_weights:
        ls = [top_state(x, 0) for x in weights[a]]
        rs = [top_state(y, 1) for y in weights[b]]
        phases.append(tuple(tuple(
            (local(x, pl, lpos) + local(y, pr, rpos) + mixed(x, y)) % modulus for y in rs) for x in ls))
    return _EdgeRule(allowed, left_vector, right_vector, constant % modulus, tuple(phases))


def _visible_characters(group, vectors, modulus):
    """Image of the dual group on the allowed incident vectors."""
    seen = {(0,) * len(vectors)}
    for basis in group.basis():
        shift = tuple(group.pair(basis, v, modulus) for v in vectors)
        coset = seen
        while True:
            coset = {tuple((a + b) % modulus for a, b in zip(x, shift)) for x in coset}
            if coset <= seen:
                break
            seen |= coset
    return tuple(sorted(seen))


def compile_models(data, tables, vertices, variants, *, modulus=None):
    """Compile supplied local masks and geometric edge variants into both models.

    vertices maps vertex labels to LocalVertex objects.
    variants maps (source_label, target_label, edge_kind) to EdgeVariant,
    or to None for a forbidden kind. Use edge_variants() to generate all
    geometrical variants and multiplicity_rays() to expand a fixed mask.
    This interface leaves enumeration of candidate masks to the caller.
    """
    m = data.modulus if modulus is None else modulus
    if type(m) is not int or m < 2 or any(m % c.exponent for c in data.colors.values()):
        raise ValueError("phase modulus must kill all local color groups")
    arithmetic = Cyclotomic(m)
    tables = data.color_tables(tables)
    pairs = tuple(tuple(product(alphabet, repeat=2)) for alphabet in data.letters)
    types, groups = {}, {}
    weights = ({}, {})
    for label, vertex in vertices.items():
        types[label] = vertex.site
        left, right = _validate_vertex(data, vertex, m, pairs[vertex.site])
        top = vertex.stabilizer
        groups[label] = AbelianGroup((*data.colors[top].moduli, *((m,) * len(vertex.masks[top]))))
        for k, side in enumerate((left, right)):
            weights[k][label] = side
    rules = {}
    incidences = {a: [] for a in vertices}
    offsets = {}
    for key, variant in variants.items():
        a, b, _ = key
        if a not in types or b not in types or types[a] >= types[b]:
            raise ValueError("compile only increasing type pairs of supplied vertex labels")
        if variant is None:
            continue
        rule = _compile_edge(data, tables, m, vertices, pairs, weights, key, variant)
        rules[key] = rule
        if rule.allowed:
            for side, label, vector in ((0, a, rule.left_vector), (1, b, rule.right_vector)):
                offsets[key, side] = len(incidences[label])
                incidences[label].append(vector)
    states = ({}, {})
    for a, vectors in incidences.items():
        # All characters in one fiber of the restriction to these vectors
        # are twins. The homomorphism has equally large fibers, so their
        # combined weight is n divided by the image size.
        dual = _visible_characters(groups[a], vectors, m)
        for k in (0, 1):
            states[k][a] = tuple((i, rho, n / len(dual)) for i, n in enumerate(weights[k][a].values()) for rho in dual)
    model_weights = tuple({a: tuple(n for _, _, n in values) for a, values in model.items()} for model in states)
    matrices = ({}, {})
    for key, rule in rules.items():
        if not rule.allowed:
            continue
        a, b, _ = key
        u, v = offsets[key, 0], offsets[key, 1]
        for k in (0, 1):
            def entry(x, y, rho, tau):
                phase = rule.phases[k][x][y] + k * rule.constant + rho[u] + tau[v]
                return arithmetic.roots[phase % m]

            matrices[k][key] = tuple(tuple(entry(x, y, rho, tau) for y, tau, _ in states[k][b])
                                     for x, rho, _ in states[k][a])
    models = tuple(Model(arithmetic, types, model_weights[k], matrices[k]) for k in (0, 1))
    return CompiledModels(*models, rules, groups, weights)
