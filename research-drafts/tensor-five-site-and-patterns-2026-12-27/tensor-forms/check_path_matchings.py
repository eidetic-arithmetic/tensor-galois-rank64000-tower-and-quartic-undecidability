"""Finite weighted-path and image-quotient replay for the matching criterion.

At level 3 every finite group tested is cyclic of order 1, 2 or 3. Thus a
path is represented exactly by its endpoints and signed edge flow modulo 6.
Weights here are signed C2 x C3 triangle readings with natural pullback.
The replay concerns the finite combinatorial argument, using these weights
directly instead of arithmetic realizations of marked arrays.
"""

from collections import Counter, deque
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product


def faces(rank, start):
    return tuple(face for size in range(start, rank + 1) for face in combinations(range(rank), size))


def representatives(entries):
    return tuple(sorted(set(entries)))


def combine(*values):
    return tuple(sum(v[i] for v in values) % m for i, m in enumerate((2, 3)))


def inverse(value):
    return tuple(-x % m for x, m in zip(value, (2, 3)))


@dataclass(frozen=True)
class Diagram:
    edges: tuple
    action: tuple = ()

    def __post_init__(self):
        if not self.action:
            object.__setattr__(self, "action", tuple(range(len(self.edges))))
        assert sorted(self.action) == list(range(len(self.edges)))
        assert self.is_map(self, self.action, equivariant=False)
        assert len(set(self.edges)) == len(self.edges)
        for i in range(self.rank):
            profiles = {}
            for e, edge in enumerate(self.edges):
                profile = tuple(self.components(f)[e] for f in faces(self.rank, 3) if len(f) == 3 and i in f)
                assert profiles.setdefault(edge[i], profile) == profile
            assert len(profiles) == len(set(profiles.values()))

    @property
    def rank(self):
        return len(self.edges[0])

    @cache
    def components(self, face):
        labels = list(range(len(self.edges)))
        for i in face:
            for a, b in combinations(range(len(self.edges)), 2):
                if self.edges[a][i] == self.edges[b][i]:
                    low, high = sorted((labels[a], labels[b]))
                    labels = [low if j == high else j for j in labels]
        return tuple(labels)

    def is_map(self, target, mapping, *, equivariant=True):
        if equivariant and any(mapping[self.action[e]] != target.action[mapping[e]] for e in range(len(mapping))):
            return False
        for i in range(self.rank):
            images = {}
            for e, edge in enumerate(self.edges):
                v = target.edges[mapping[e]][i]
                if images.setdefault(edge[i], v) != v:
                    return False
        return True

    def injective(self, target, mapping):
        return all(len({edge[i] for edge in self.edges}) == len({target.edges[e][i] for e in mapping})
                   for i in range(self.rank))

    @cache
    def maps(self, target):
        return tuple(m for m in product(range(len(target.edges)), repeat=len(self.edges)) if self.is_map(target, m))

    def vertex_partitions(self, site):
        vertices = tuple(dict.fromkeys(e[site] for e in self.edges))
        partitions = [(0,)]
        for _ in vertices[1:]:
            partitions = [p + (v,) for p in partitions for v in range(max(p) + 2)]
        return tuple(dict(zip(vertices, p)) for p in partitions)

    @cache
    def quotients(self):
        quotients = []
        for partitions in product(*(self.vertex_partitions(i) for i in range(self.rank))):
            if all(len(set(p.values())) == len(p) for p in partitions):
                continue
            edges = tuple(tuple(partitions[i][v] for i, v in enumerate(e)) for e in self.edges)
            distinct = tuple(dict.fromkeys(edges))
            projection = tuple(distinct.index(e) for e in edges)
            action = [None] * len(distinct)
            for e, a in enumerate(projection):
                b = projection[self.action[e]]
                if action[a] is not None and action[a] != b:
                    break
                action[a] = b
            else:
                try:
                    target = Diagram(distinct, tuple(action))
                except AssertionError:
                    continue
                assert self.is_map(target, projection)
                quotients.append((target, projection))
        return tuple(quotients)


def together(left, right):
    pairs = tuple(product(range(len(left.edges)), range(len(right.edges))))
    edges = tuple(tuple(zip(left.edges[a], right.edges[b])) for a, b in pairs)
    action = tuple(pairs.index((left.action[a], right.action[b])) for a, b in pairs)
    return Diagram(edges, action)


def relabel(flow, index, size):
    result = [0] * size
    for value, j in zip(flow, index):
        result[j] = (result[j] + value) % 6
    return tuple(result)


class LevelGraph:
    def __init__(self, edges, phases, action):
        self.edges = edges
        self.phases = phases
        self.action = action
        self.steps = {}
        for i, (x, y) in enumerate(edges):
            self.steps.setdefault(x, []).append((y, i, 1))
            self.steps.setdefault(y, []).append((x, i, -1))

    @cache
    def reachable(self, start):
        zero = (0,) * len(self.edges)
        seen = {(start, zero)}
        pending = deque([(start, zero)])
        paths = {}
        while pending:
            current, flow = pending.popleft()
            paths.setdefault(current, []).append(flow)
            for end, i, sign in self.steps.get(current, ()):
                step = end, flow[:i] + ((flow[i] + sign) % 6,) + flow[i + 1:]
                if step not in seen:
                    seen.add(step)
                    pending.append(step)
        return paths

    @cache
    def weight(self, flow):
        return combine(*((v * a, v * b) for v, (a, b) in zip(flow, self.phases)))


@dataclass(frozen=True)
class Term:
    side: int
    kind: int
    diagram: Diagram
    forgotten: tuple
    phases: tuple
    degree: tuple


class Case:
    def __init__(self, coefficient, types, matching, premise_phases, terms):
        self.types = types
        self.terms = terms
        self.rank = coefficient.rank
        self.faces = faces(self.rank, 3)
        self.triples = tuple(f for f in self.faces if len(f) == 3)
        self.graphs = {}
        self.edge_indices = {}
        left, right = (together(coefficient, d) for d in types)
        assert len(left.edges) == len(right.edges) == len(matching)
        assert sorted(matching) == list(range(len(matching)))
        assert left.is_map(right, matching)
        assert right.is_map(left, tuple(matching.index(i) for i in range(len(matching))))
        for face in self.faces:
            p = coefficient.components(face)
            x, y = (d.components(face) for d in types)
            readings = tuple(product(representatives(p), representatives(x)))
            matched = {}
            for i, j in enumerate(matching):
                a, b = divmod(i, len(x))
                c, d = divmod(j, len(y))
                pair = p[a], x[b]
                target = p[c], y[d]
                assert matched.setdefault(pair, target) == target
            endpoints = tuple(((0, b), (1, matched[a, b][1])) for a, b in readings)
            weights = tuple(combine(premise_phases.get((face, a), (0, 0)),
                                    inverse(premise_phases.get((face, matched[a, b][0]), (0, 0))))
                            for a, b in readings)
            self.edge_indices[face] = readings
            action = tuple(readings.index((p[coefficient.action[a]], x[types[0].action[b]])) for a, b in readings)
            self.graphs[face] = LevelGraph(endpoints, weights, action)
        self.projections = {}
        for f in self.faces:
            for g in self.faces:
                if f != g and set(f) <= set(g):
                    p, x = coefficient.components(g), types[0].components(g)
                    self.projections[f, g] = tuple(self.edge_indices[g].index((p[a], x[b]))
                                                   for a, b in self.edge_indices[f])
        for term in terms:
            assert term.diagram.is_map(types[term.kind], term.forgotten)

    @cache
    def arrows(self, q, source, target):
        source_kind, source_map = source
        target_kind, target_map = target
        coordinates = tuple((f, i) for f in self.faces for i in representatives(q.components(f)))
        positions = {coordinate: j for j, coordinate in enumerate(coordinates)}
        choices = []
        for f, i in coordinates:
            start = source_kind, self.types[source_kind].components(f)[source_map[i]]
            end = target_kind, self.types[target_kind].components(f)[target_map[i]]
            choices.append(self.graphs[f].reachable(start).get(end, ()))
        counts = Counter()
        for family in product(*choices):
            for j, (f, i) in enumerate(coordinates):
                graph = self.graphs[f]
                transported = positions[f, q.components(f)[q.action[i]]]
                if relabel(family[j], graph.action, len(graph.edges)) != family[transported]:
                    break
                for g in self.faces:
                    if (f, g) in self.projections:
                        other = positions[g, q.components(g)[i]]
                        if relabel(family[j], self.projections[f, g], len(self.graphs[g].edges)) != family[other]:
                            break
                else:
                    continue
                break
            else:
                counts[tuple(self.graphs[f].weight(family[j])
                             for j, (f, _) in enumerate(coordinates) if f in self.triples)] += 1
        return counts

    @cache
    def markings(self, q):
        result = {}
        for t, term in enumerate(self.terms):
            weights = dict(term.phases)
            for mapping in q.maps(term.diagram):
                path_end = term.kind, tuple(term.forgotten[e] for e in mapping)
                weight = tuple(weights.get((f, term.diagram.components(f)[mapping[i]]), (0, 0))
                               for f in self.triples for i in representatives(q.components(f)))
                result[t, mapping] = term.side, term.degree, path_end, weight
        return result

    def related(self, q, a, b):
        _, r, source, omega_a = self.markings(q)[a]
        _, s, target, omega_b = self.markings(q)[b]
        needed = tuple(combine(x, inverse(y)) for x, y in zip(omega_a, omega_b))
        return r == s and needed in self.arrows(q, source, target)

    @cache
    def classes(self, q):
        markings = tuple(self.markings(q))
        partition = {}
        for mark in markings:
            cls = frozenset(other for other in markings if self.related(q, mark, other))
            assert mark in cls
            for other in cls:
                assert partition.setdefault(other, cls) == cls
        return partition

    @cache
    def direct_counts(self, q):
        """Actual path multiplicities, as in the finite tests."""
        tests = []
        for kind, diagram in enumerate(self.types):
            for start in q.maps(diagram):
                left, right = Counter(), Counter()
                for side, degree, target, weight in self.markings(q).values():
                    counts = (left, right)[side]
                    for shift, multiplicity in self.arrows(q, (kind, start), target).items():
                        record = degree, tuple(combine(x, y) for x, y in zip(weight, shift))
                        counts[record] += multiplicity
                tests.append((left, right))
        return tuple(tests)

    @cache
    def recovered_injections(self, q):
        classes = self.classes(q)
        recovered = Counter((classes[mark], value[0]) for mark, value in self.markings(q).items())
        for quotient, projection in q.quotients():
            for (cls, side), count in self.recovered_injections(quotient).items():
                pulled = {classes[t, tuple(mapping[i] for i in projection)] for t, mapping in cls}
                assert len(pulled) == 1
                recovered[pulled.pop(), side] -= count
        direct = Counter(
            (classes[t, m], value[0]) for (t, m), value in self.markings(q).items()
            if q.injective(self.terms[t].diagram, m)
        )
        assert recovered == direct
        return recovered

    def balanced(self, q):
        raw = all(a == b for a, b in self.direct_counts(q))
        class_counts = all(
            sum(self.terms[t].side == 0 for t, _ in cls) == sum(self.terms[t].side == 1 for t, _ in cls)
            for cls in set(self.classes(q).values())
        )
        assert raw == class_counts
        self.recovered_injections(q)
        return raw

    def has_matching(self):
        # Assemble each disjoint union with tagged vertices and the given action.
        sides = []
        for side in (0, 1):
            edges, indices, action = [], [], []
            for t, term in enumerate(self.terms):
                if term.side != side:
                    continue
                action.extend(len(edges) + a for a in term.diagram.action)
                edges.extend(tuple((t, v) for v in e) for e in term.diagram.edges)
                indices.extend((t, e) for e in range(len(term.diagram.edges)))
            sides.append((Diagram(tuple(edges), tuple(action)), indices))
        (left, left_indices), (right, right_indices) = sides
        if len(left.edges) != len(right.edges):
            return False
        for mapping in permutations(range(len(right.edges))):
            if not left.is_map(right, mapping):
                continue
            back = tuple(mapping.index(i) for i in range(len(mapping)))
            if not right.is_map(left, back):
                continue
            for orbit in full_orbits(left):
                keys = tuple(left_indices[e] for e in orbit)
                images = tuple(right_indices[mapping[e]] for e in orbit)
                t, u = keys[0][0], images[0][0]
                assert all(i == t for i, _ in keys) and all(i == u for i, _ in images)
                action = tuple(orbit.index(left.action[e]) for e in orbit)
                q = Diagram(tuple(left.edges[e] for e in orbit), action)
                a, b = (t, tuple(e for _, e in keys)), (u, tuple(e for _, e in images))
                if not self.related(q, a, b):
                    break
            else:
                return True
        return False


def full_orbits(diagram):
    components = diagram.components(tuple(range(diagram.rank)))
    pending = set(range(len(diagram.edges)))
    while pending:
        first = min(pending)
        orbit = {first}
        while True:
            incident = {components[e] for e in orbit}
            new = orbit | {diagram.action[e] for e in orbit} | {e for e, c in enumerate(components) if c in incident}
            if orbit == new:
                break
            orbit = new
        yield tuple(sorted(orbit))
        pending -= orbit


def test_case(case, auxiliaries, expected):
    tests = [case.balanced(q) for q in auxiliaries]
    assert case.has_matching() == expected
    assert all(tests) == expected
    return sum(len(case.direct_counts(q)) for q in auxiliaries)


def diagonal(rank, size, action=()):
    return Diagram(tuple((i,) * rank for i in range(size)), action)


def term(side, kind, diagram, *, phases=(), degree=(3, 3, 3), forgotten=None):
    if forgotten is None:
        forgotten = tuple(range(len(diagram.edges)))
    return Term(side, kind, diagram, forgotten, tuple(phases), degree)


def rank_three():
    triangle = (0, 1, 2)
    x = y = diagonal(3, 2)
    p = diagonal(3, 2)
    phase = {(triangle, 1): (1, 1)}
    # Coefficient labels are exchanged. The first two crossings exchange
    # endpoint names, whereas the other two preserve them.
    matching = (3, 2, 0, 1)
    aux = tuple(diagonal(3, n) for n in (1, 2))
    left = term(0, 0, x)
    right = term(1, 1, y, phases=(((triangle, 0), (1, 0)), ((triangle, 1), (1, 0))))
    case = Case(p, (x, y), matching, phase, (left, right))
    q = aux[0]
    a, b = (0, (0,)), (1, (1,))
    assert case.arrows(q, a, a) == Counter({((0, j),): 2 for j in range(3)})
    assert case.arrows(q, a, b) == Counter({((1, j),): 2 for j in range(3)})
    graph = case.graphs[triangle]
    crossing = (1, 0, 0, 0)
    assert graph.weight(crossing) == (1, 2)
    assert graph.weight((5, 0, 0, 0)) == (1, 1)
    adjustment = next(loop for loop in graph.reachable((0, 0))[(0, 0)] if graph.weight(loop) == (0, 1))
    repaired = tuple((a + b) % 6 for a, b in zip(crossing, adjustment))
    assert repaired in graph.reachable((0, 0))[(1, 1)] and graph.weight(repaired) == (1, 0)
    count = test_case(case, aux, True)
    pure = Case(p, (x, y), matching, phase, (left, term(1, 1, y)))
    count += test_case(pure, aux, False)
    wrong_degree = Case(p, (x, y), matching, phase, (left, term(1, 1, y, phases=right.phases, degree=(6, 3, 3))))
    count += test_case(wrong_degree, aux, False)
    assert sum(all(case.related(q, (0, (i,)), (1, (permutation[i],))) for i in range(2))
               for permutation in permutations(range(2))) == 2
    print(f"rank-three signed C2 x C3 flows: {count} starts across twisted, pure and wrong-degree cases")
    print("  two path matchings with the twist; all 3 loop weights occur, each with 2 level-3 arrows")
    print("  removing the C2 twist or changing one pair degree prevents matching")


def loop_signs_and_term_occurrences():
    triangle = (0, 1, 2)
    point = diagonal(3, 1)
    p = diagonal(3, 3)
    phase = {(triangle, 1): (1, 0), (triangle, 2): (1, 0)}
    terms = (
        term(0, 0, point),
        term(0, 0, point, degree=(6, 3, 3)),
        term(1, 1, point, degree=(6, 3, 3)),
        term(1, 1, point),
    )
    case = Case(p, (point, point), (1, 2, 0), phase, terms)
    assert case.arrows(point, (0, (0,)), (0, (0,))) == Counter({((0, 0),): 18, ((1, 0),): 18})
    assert case.arrows(point, (0, (0,)), (1, (0,))) == Counter({((0, 0),): 18, ((1, 0),): 18})
    graph = case.graphs[triangle]
    assert graph.weight((1, 0, 0)) == (1, 0) and graph.weight((0, 1, 0)) == (0, 0)
    assert (1, 5, 0) in graph.reachable((0, 0))[(0, 0)] and graph.weight((1, 5, 0)) == (1, 0)
    count = test_case(case, (point, diagonal(3, 2)), True)

    bad_terms = terms[:3] + (term(1, 1, point, phases=(((triangle, 0), (0, 1)),)),)
    bad = Case(p, (point, point), (1, 2, 0), phase, bad_terms)
    count += test_case(bad, (point, diagonal(3, 2)), False)
    for left, right in bad.direct_counts(point):
        assert sum(left.values()) == sum(right.values())
    print(f"multiple term occurrences: {count} starts with matching pair degrees and C2 loop changes")
    print("  adding a C3 coefficient twist defeats the matching although total unweighted arrow counts agree")


def arbitrary_actions():
    triangle = (0, 1, 2)
    x = diagonal(3, 2)
    y = diagonal(3, 2, (1, 0))
    p = diagonal(3, 2, (1, 0))
    # Exchange endpoint labels only above coefficient label 1.
    matching = (0, 1, 3, 2)
    aux = (diagonal(3, 1), diagonal(3, 2), diagonal(3, 2, (1, 0)))
    incompatible = Case(p, (x, y), matching, {}, (term(0, 0, x), term(1, 1, y)))
    assert not any(len(set(m)) == 2 for m in x.maps(y))
    count = test_case(incompatible, aux, False)
    lift = together(p, x)
    left = term(0, 0, lift, forgotten=(0, 1, 0, 1))
    right = term(1, 1, together(p, y), forgotten=(0, 1, 0, 1))
    compatible = Case(p, (x, y), matching, {(triangle, 0): (0, 0)}, (left, right))
    count += test_case(compatible, aux, True)
    assert len(p.maps(p)) == 2
    print(f"equivariant X and Y with different actions: {count} starts")
    print("  the same premise permutation gives an obstruction on X,Y and a matching on the coefficient products")


def quotient_and_faces():
    triangle = (1, 2, 3)
    chain = Diagram(((0, 0, 0, 0), (0, 1, 1, 1)))
    point = diagonal(4, 1)
    aux = [point, diagonal(4, 2)]
    aux.extend(Diagram(((0, 0, 0, 0), tuple(int(j != i) for j in range(4)))) for i in range(4))
    phase = {(triangle, 1): (1, 1)}
    left = term(0, 0, chain, degree=(3,) * 6)
    right = term(1, 1, chain, phases=(((triangle, 0), (1, 0)), ((triangle, 1), (1, 0))), degree=(3,) * 6)
    case = Case(chain, (chain, chain), (2, 3, 1, 0), phase, (left, right))
    count = test_case(case, aux, True)
    collapse = (0, 0)
    assert any(q == point and p == collapse for q, p in chain.quotients())
    x, y = (0, (0, 1)), (1, (0, 0))
    assert x[1][0] != x[1][1] and y[1][0] == y[1][1]
    assert case.related(chain, x, y)
    for lifted in case.classes(chain)[y]:
        assert case.related(chain, x, lifted)
    compatible_flows = case.arrows(chain, (0, (0, 1)), (1, (0, 0)))
    assert len(compatible_flows) == 9 and set(compatible_flows.values()) == {4}
    # At the distinguished triangle there are two independently chosen paths.
    # All their upper projections have the same flow, the single crossing.
    assert len(case.graphs[(0, 1, 2, 3)].edges) == 1
    print(f"four-site incidence: {count} starts on all six trivial-action auxiliary types of at most two edges")
    print("  identity start cannot factor through the point quotient, but its class contains a constant target")
    print("  subtracting quotient classes recovers direct injective counts with compatible triangle and full paths")


if __name__ == "__main__":
    rank_three()
    loop_signs_and_term_occurrences()
    arbitrary_actions()
    quotient_and_faces()
