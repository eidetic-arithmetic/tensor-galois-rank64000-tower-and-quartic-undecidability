"""Independent evaluations and interpolation checks for arbitrary phase models."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from higher_phases import AbelianGroup, FiveSiteData, GaloisGroup, PointedAlphabet
from phase_models import (
    Cyclotomic, EdgeVariant, Graph, LocalVertex, Model, State, Transition,
    compare_models, compile_models, edge_variants, multiplicity_rays, positive_multiplicities,
    vertex_labels_from_masks,
)


def direct_value(model, graph):
    field = model.arithmetic.field
    total = field.zero
    domains = [range(len(model.weights[label])) for label in graph.labels]
    for xs in product(*domains):
        term = field.one
        for label, x in zip(graph.labels, xs):
            term *= field.convert(model.weights[label][x])
        for u, v, kind in graph.edges:
            key = graph.labels[u], graph.labels[v], kind
            if key not in model.matrices:
                term = field.zero
                break
            term *= model.matrices[key][xs[u]][xs[v]]
        total += term
    return total


def evaluate_witness(a, b):
    result = compare_models(a, b, witness=True)
    assert not result.equivalent
    graph = result.graph
    assert len(graph.labels) <= result.vertex_bound
    assert max(Counter((u, v) for u, v, _ in graph.edges).values(), default=0) <= result.parallel_bound
    values = direct_value(a, graph), direct_value(b, graph)
    assert values[0] != values[1] and values == result.values
    return graph


def check_models():
    arithmetic = Cyclotomic(4)
    sig = {"x": 0, "y": 1, "z": 1}
    edge = ("x", "y", "one")
    second = ("x", "y", "two")
    a = Model(arithmetic, sig, {"x": (1, 1, 3), "y": (1, 2), "z": (Fraction(2, 3),)},
              {edge: ((1, 1), (1, 1), (-1, -1)), second: ((1, 1), (1, 1), (1, 1))})
    b = Model(arithmetic, sig, {"x": (3, 2), "y": (3,), "z": (Fraction(1, 3), Fraction(1, 3))},
              {edge: ((-1,), (1,)), second: ((1,), (1,))})
    result = compare_models(a, b, witness=True)
    assert result.equivalent and result.isomorphism == {("x", 0): 1, ("x", 1): 0, ("y", 0): 0, ("z", 0): 0}
    graphs = [Graph(("x", "x", "y", "z"), tuple(
        (u, 2, kind) for (u, kind), n in zip(product((0, 1), ("one", "two")), powers) for _ in range(n)))
        for powers in product(range(3), repeat=4)]
    assert all(direct_value(a, g) == direct_value(b, g) == a.evaluate(g) == b.evaluate(g) for g in graphs)

    c = Model(arithmetic, sig, {"x": (1, 1), "y": (1,), "z": (1,)},
              {edge: ((1,), (-1,)), second: ((1,), (-1,))})
    d = Model(arithmetic, sig, {"x": (1, 1), "y": (1,), "z": (1,)},
              {edge: ((1,), (-1,)), second: ((-1,), (1,))})
    g = evaluate_witness(c, d)
    assert any(n > 1 for n in Counter((u, v) for u, v, _ in g.edges).values())
    assert all(c.evaluate(Graph(("x", "y"), ((0, 1, k),) * n))
               == d.evaluate(Graph(("x", "y"), ((0, 1, k),) * n))
               for n, k in product(range(5), ("one", "two")))

    weights = {"x": (1, 3), "y": (1, 1), "z": (1,)}
    identity = ((1, 0), (0, 1))
    weighted_a = Model(arithmetic, sig, weights, {edge: identity})
    weighted_b = Model(arithmetic, sig, {**weights, "x": (2, 2)}, {edge: identity})
    assert len(evaluate_witness(weighted_a, weighted_b).labels) >= 3
    empty = Model(arithmetic, sig, {"x": (), "y": (1,), "z": (1,)}, {})
    evaluate_witness(empty, weighted_a)
    i = arithmetic.roots[1]
    imaginary = Model(arithmetic, sig, {"x": (1, 1), "y": (1,), "z": (1,)}, {edge: ((i,), (-i,))})
    real = Model(arithmetic, sig, {"x": (1, 1), "y": (1,), "z": (1,)}, {edge: ((1,), (-1,))})
    assert real.evaluate(Graph(("x", "y"), ((0, 1, "one"),))) == imaginary.evaluate(
        Graph(("x", "y"), ((0, 1, "one"),)))
    assert len(evaluate_witness(real, imaginary).edges) == 2
    print(f"Model oracle: {len(graphs)} graphs agree after row-and-column twin merging; mixed parallel kinds and weight-only differences certified")


def check_rays():
    x = State((0, 0, 0, 0), (0, 0))
    ts = tuple(Transition(x, x, p) for p in product(range(2), repeat=2))
    rays = tuple(multiplicity_rays((0, 1), ts))
    assert {tuple(ray[t] for t in ts) for ray in rays} == {(1, 0, 0, 1), (0, 1, 1, 0)}
    positive = positive_multiplicities((0, 1), ts)
    assert positive == dict.fromkeys(ts, 1)
    assert tuple(multiplicity_rays((0, 1), ts, equalities=((ts[0], ts[1]),))) == (positive,)
    assert positive_multiplicities((0, 1), ts[:3]) is None
    print("Local degree cones: both bistochastic rays, their positive sum, normalizer equality, and an impossible support checked")


def make_data(galois, groups, colors, moves=(), **kwargs):
    actions = tuple(tuple(dict(zip(f.elements(), m)) if m else {a: a for a in f.elements()}
                          for m in (moves[i] if moves else (None,) * len(galois.elements)))
                    for i, f in enumerate(groups))
    return FiveSiteData(galois, groups, actions, colors, **kwargs)


def local_vertex(data, site, subgroup, permutations, anchor):
    size = len(data.letters[site])
    state = State((0,) * (size * size), anchor)
    masks = {h: {Transition(state, state, (a, p[a])): 1 for a in data.fixed(site, h)}
             for h, p in permutations.items()}
    return LocalVertex(site, subgroup, anchor, masks)


def check_rational_compiler():
    galois = GaloisGroup(((0,),))
    h = galois.whole
    bit = PointedAlphabet((0, 1), 0)
    unit = PointedAlphabet((0,), 0)
    data = make_data(galois, (bit, bit, bit, unit, unit), {h: AbelianGroup((2,))})
    vertices = {i: local_vertex(data, i, h, {h: {0: 1, 1: 0}}, (0, 1)) for i in range(3)}
    pairs = tuple(combinations(range(3), 2))
    tables = {(i, j, h, a, b): (a * b,) if (i, j) in pairs else (0,) for i, j, h, a, b in data.table_keys()}
    kinds = {(i, j, "active"): EdgeVariant(0, 0, h, (1,)) for i, j in pairs}
    compiled = compile_models(data, tables, vertices, kinds)
    assert all(ws == (Fraction(1, 2), Fraction(1, 2)) for ws in compiled.left.weights.values())
    assert all(group.exponent == 2 and len(tuple(group.elements())) == 8 for group in compiled.groups.values())
    count = 0
    for multiplicities in product(range(3), repeat=3):
        edge_list = tuple((i, j, "active") for (i, j), n in zip(pairs, multiplicities) for _ in range(n))
        graph = Graph((0, 1, 2), edge_list)
        degrees = Counter(v for i, j, _ in edge_list for v in (i, j))
        # The transition is a -> a+1. Independently, each edge change
        # is a+b+1; the two vertex sums vanish exactly for even degrees.
        expected = (0, 0) if any(n % 2 for n in degrees.values()) else (1, (-1)**len(edge_list))
        assert compiled.direct(graph) == expected
        assert tuple(direct_value(model, graph) for model in (compiled.left, compiled.right)) == expected
        count += 1
    graph = evaluate_witness(compiled.left, compiled.right)
    assert compiled.direct(graph)[0] != compiled.direct(graph)[1]
    print(f"Rational compiler: exact character averaging matches parity on {count} multigraphs; triangle obstruction recovered")


def check_galois_compiler():
    galois = GaloisGroup(((0, 1), (1, 0)))
    trivial, whole = galois.identity, galois.whole
    letters = PointedAlphabet(("*", "a", "b"), "*")
    unit = PointedAlphabet(("*",), "*")
    colors = {trivial: AbelianGroup((2, 2)), whole: AbelianGroup((2,))}
    acts = ((None, ("*", "b", "a")), (None, ("*", "b", "a")), *((None, None),) * 3)

    def restrict(h, j, c):
        return c if h == j else (c[0], c[0])

    def transport(g, h, c):
        return tuple(reversed(c)) if h == trivial and g else c

    data = make_data(galois, (letters, letters, unit, unit, unit), colors, acts,
                     restriction=restrict, transport=transport)
    tables = {(i, j, h, a, b): tuple(int((i, j) == (0, 1) and a == b) for _ in colors[h].moduli)
              for i, j, h, a, b in data.table_keys()}
    star = {"*": "*"}
    identity = {"*": "*", "a": "a", "b": "b"}
    swap = {"*": "*", "a": "b", "b": "a"}
    transposition = {"*": "a", "a": "*", "b": "b"}
    vertices = {
        "left": local_vertex(data, 0, whole, {whole: star, trivial: swap}, ("*", "*")),
        "right": local_vertex(data, 1, whole, {whole: star, trivial: identity}, ("*", "*")),
        "movable-left": local_vertex(data, 0, trivial, {trivial: transposition}, ("*", "a")),
        "movable-right": local_vertex(data, 1, trivial, {trivial: transposition}, ("*", "a")),
    }
    for v in vertices.values():
        masks = {h: tuple(ts) for h, ts in v.masks.items()}
        assert tuple(vertex_labels_from_masks(data, v.site, v.stabilizer, v.anchor, masks)) == (v,)
    variants = {
        ("left", "right", "proper"): EdgeVariant(0, 0, trivial, (1, 0)),
        ("left", "right", "whole"): EdgeVariant(0, 0, whole, (1,)),
        ("movable-left", "movable-right", "same"): EdgeVariant(0, 0, trivial, (1, 0)),
        ("movable-left", "movable-right", "moved"): EdgeVariant(1, 1, trivial, (1, 0)),
        ("movable-left", "movable-right", "different"): EdgeVariant(1, 0, trivial, (1, 0)),
    }
    generated = tuple(edge_variants(data, vertices["left"], vertices["right"]))
    assert len(generated) == 6
    assert variants["left", "right", "proper"].geometric_edges(data, vertices["left"], vertices["right"]) == (
        (0, 0), (0, 0))
    orbit = variants["left", "right", "proper"].geometric_orbit(data, vertices["left"], vertices["right"])
    assert tuple((e.coset, e.character) for e in orbit) == ((0, (1, 0)), (1, (0, 1)))
    compiled = compile_models(data, tables, vertices, variants)
    assert not compiled.rules["left", "right", "proper"].allowed
    assert compiled.rules["left", "right", "whole"].allowed
    assert compiled.rules["movable-left", "movable-right", "same"].allowed
    assert compiled.rules["movable-left", "movable-right", "moved"].allowed
    assert not compiled.rules["movable-left", "movable-right", "different"].allowed
    assert compiled.rules["movable-left", "movable-right", "same"].left_vector[:2] == (1, 0)
    assert compiled.rules["movable-left", "movable-right", "moved"].left_vector[:2] == (0, 1)

    for u, v, kind in variants:
        allowed = kind in ("whole", "same", "moved")
        for n in range(4):
            graph = Graph((u, v), ((0, 1, kind),) * n)
            expected = (1, 1) if n == 0 or (allowed and n % 2 == 0) else (0, 0)
            assert compiled.direct(graph) == expected
            assert tuple(direct_value(model, graph) for model in (compiled.left, compiled.right)) == expected
    print("Galois compiler: proper stabilizer rejects an edge with parallel geometric lifts; moved cosets swap character coordinates and change admissibility")


if __name__ == "__main__":
    check_models()
    check_rays()
    check_rational_compiler()
    check_galois_compiler()
