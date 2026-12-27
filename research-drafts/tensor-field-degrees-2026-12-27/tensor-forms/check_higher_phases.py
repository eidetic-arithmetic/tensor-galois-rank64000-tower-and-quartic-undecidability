"""Independent exact checks and finite colored witnesses for higher-phases.tex."""

from collections import Counter
from itertools import combinations, product
from random import Random

from higher_phases import (
    PAIRS, AbelianGroup, EdgeOrbit, EquivariantGraph, FiveSiteData,
    GaloisGroup, ModularSystem, PointedAlphabet, conditional_system, decide_conditional,
    decide_original, original_system, phase_graph_system, rational_facet_obstruction,
    simultaneous_corrections,
)


TRIVIAL = AbelianGroup()
BIT = AbelianGroup((2,))
C3 = AbelianGroup((3,))
SPLIT = GaloisGroup(((0,),))
QUADRATIC = GaloisGroup(((0, 1), (1, 0)))


def identity_action(group, galois):
    return tuple({a: a for a in group.elements()} for _ in galois.elements)


def split_data(facets, colors):
    return FiveSiteData(SPLIT, facets, tuple(identity_action(f, SPLIT) for f in facets),
                        {SPLIT.whole: colors})


def verify_certificate(system, result):
    m = system.modulus
    if result.passes:
        assignment = [result.assignment[label] for label, _ in system.unknowns]
        assert all(0 <= val < n for (_, n), val in zip(system.unknowns, assignment))
        for row, rhs in zip(system.rows, system.rhs):
            assert (sum(c * assignment[j] for j, c in row.items()) - rhs) % m == 0
    else:
        coefficients = [result.certificate.get(label, 0) for label in system.labels]
        for j in range(len(system.unknowns)):
            assert sum(c * row.get(j, 0) for c, row in zip(coefficients, system.rows)) % m == 0
        assert sum(c * rhs for c, rhs in zip(coefficients, system.rhs)) % m != 0


def direct_modular(system):
    return any(all((sum(a * x[j] for j, a in row.items()) - b) % system.modulus == 0
                   for row, b in zip(system.rows, system.rhs))
               for x in product(*(range(n) for _, n in system.unknowns)))


def check_modular():
    rng = Random(342617)
    count = 0
    for m in (1, 2, 4, 6, 12):
        orders = [n for n in range(1, m + 1) if m % n == 0]
        for _ in range(36):
            system = ModularSystem(m)
            ds = [rng.choice(orders) for _ in range(rng.randrange(5))]
            for j, d in enumerate(ds):
                system.add_unknown(j, d)
            for i in range(rng.randrange(6)):
                row = {j: rng.randrange(d) * (m // d) for j, d in enumerate(ds)}
                system.add_row(i, row, rng.randrange(m))
            result = system.solve()
            assert result.passes == direct_modular(system)
            verify_certificate(system, result)
            count += 1
    print(f"Modular solver: {count} mixed-order and empty systems match enumeration; each certificate replayed")


def signed_star(graph, values, vertex):
    return sum(sign * values.get(edge, 0) for edge, sign in graph.stars[vertex])


def check_simultaneous():
    galois = QUADRATIC
    groups = (C3, C3, TRIVIAL, TRIVIAL, TRIVIAL)
    inversion = tuple({a: a for a in C3.elements()} if g == 0 else {a: (-a[0] % 3,) for a in C3.elements()}
                      for g in galois.elements)
    actions = (inversion, inversion, *(identity_action(f, galois) for f in groups[2:]))
    data = FiveSiteData(galois, groups, actions, dict.fromkeys(galois.subgroups, TRIVIAL))
    assert rational_facet_obstruction(galois, actions) is None
    assert rational_facet_obstruction(galois, (({0: 0, 1: 1}, {0: 1, 1: 0}),)) == 0
    start, end = (0, (0,)), (1, (0,))
    extra = EdgeOrbit(start, end, galois.identity)
    graph = EquivariantGraph.on_letters(data, (extra, extra))
    assert all(signed_star(graph, {}, z) == 0 for z in graph.vertices)
    requests = {(e, side, a): 0 for e, edge in enumerate(graph.orbits)
                for side, endpoint in enumerate((edge.start, edge.end))
                for a in data.fixed(endpoint[0], edge.stabilizer)}
    e, other = len(graph.orbits) - 2, len(graph.orbits) - 1
    requests[e, 0, (1,)], requests[e, 0, (2,)] = 5, 3
    requests[other, 0, (1,)], requests[other, 0, (2,)] = 1, 2
    requests[e, 0, (0,)], requests[other, 0, (0,)] = 2, -2
    requests[e, 1, (1,)], requests[other, 1, (2,)] = 4, 5
    out = simultaneous_corrections(data, graph, requests, 6)
    assert all(signed_star(graph, values, z) % 6 == 0
               for values, z in product(out.circulations.values(), graph.vertices))
    assert all(out.signed_value(key) == value % 6 for key, value in requests.items())
    first = out.fibers[e, 0, (1,)]
    second = out.fibers[e, 0, (2,)]
    assert first[0] == second[0] and len(first[2]) == len(second[2]) == 1 and first[2] != second[2]
    assert len(out.fibers[e, 0, (0,)][2]) == 2
    routed = out.circulations[first[0]]
    assert any(orbit not in (e, other) for orbit, _ in routed)
    bad = dict(requests)
    bad[e, 0, (0,)] += 1
    try:
        simultaneous_corrections(data, graph, bad, 6)
    except ValueError as exc:
        assert "star sums" in str(exc)
    else:
        raise AssertionError("inconsistent star accepted")
    print(f"Simultaneous lifting: {len(requests)} exact requests on {len(graph.edges)} edges, distinct parallel fibers, and spare-edge routing")


def direct_bits(interactions, linear=()):
    """Zero edges to vertex 4 force all u equal. Enumerate the six t values."""
    return any(all(
        ((a * b if (i, j) in interactions else 0) + (a if (i, j) in linear else 0)) % 2
        == ((a * t[j, b] + b * t[i, a]) if (i, j) in interactions else 0) % 2
        for i, j in combinations(range(3), 2) for a, b in product((0, 1), repeat=2))
        for values in product((0, 1), repeat=6)
        for t in [dict(zip(product(range(3), (0, 1)), values))])


def check_original():
    data = split_data((BIT, BIT, BIT, TRIVIAL, TRIVIAL), BIT)
    tri = tuple(combinations(range(3), 2))
    count = 0
    for mask, lin in product(range(8), ((), ((0, 1),), ((1, 2),))):
        active = {edge for i, edge in enumerate(tri) if mask & (1 << i)}
        values = {(i, j, h, a, b): (((a[0] * b[0] if (i, j) in active else 0)
                                     + (a[0] if (i, j) in lin else 0)) % 2,)
                  for i, j, h, a, b in data.table_keys()}
        system = original_system(data, values)
        result = system.solve()
        assert result.passes == direct_bits(active, lin)
        verify_certificate(system, result)
        if not lin:
            for translations_only in (False, True):
                graph = phase_graph_system(data, values, translations_only=translations_only)
                witness = graph.solve()
                assert result.passes == witness.passes == (mask != 7)
                verify_certificate(graph, witness)
        count += 1
    odd = split_data((C3, C3, C3, TRIVIAL, TRIVIAL), C3)
    values = {(i, j, h, a, b): ((a[0] * b[0]) % 3 if (i, j) in tri else 0,)
              for i, j, h, a, b in odd.table_keys()}
    assert decide_original(odd, values).passes
    print(f"Original letters: {count} bit systems match direct t enumeration; full and translation phase graphs agree; odd triangle passes")


def check_arbitrary_graph():
    letters = PointedAlphabet(("a", "b", "c", "d"), "a")
    data = split_data((letters, TRIVIAL, TRIVIAL, TRIVIAL, TRIVIAL), BIT)
    colors = {(i, j, h, a, b): (int((i, j) == (0, 1) and a in ("b", "d")),)
              for i, j, h, a, b in data.table_keys()}
    system = phase_graph_system(data, colors)
    result = system.solve()
    assert result.passes is False
    verify_certificate(system, result)
    print("Arbitrary pointed alphabet: the full permutation graph certifies a nonzero obstruction")


def check_restriction():
    galois = QUADRATIC
    pair = AbelianGroup((2, 2))
    groups = (pair, BIT, TRIVIAL, TRIVIAL, TRIVIAL)
    swap = ({a: a for a in pair.elements()}, {a: tuple(reversed(a)) for a in pair.elements()})
    colors = {galois.whole: BIT, galois.identity: pair}

    def restrict(h, j, a):
        return a if h == j else (a[0], a[0])

    def transport(g, h, a):
        return tuple(reversed(a)) if h == galois.identity and g else a

    data = FiveSiteData(galois, groups, (swap, *(identity_action(y, galois) for y in groups[1:])), colors,
                        restriction=restrict, transport=transport)
    positive = {}
    negative = {}
    for i, j, h, v, w in data.pair_representatives():
        color = colors[h].zero
        if (i, j) == (0, 1):
            color = (v[0] * w[0],) if h == galois.whole else tuple(t * w[0] for t in v)
        positive[i, j, h, v, w] = color
        if (i, j) == (0, 2):
            color = (v[0],) if h == galois.whole else v
        negative[i, j, h, v, w] = color
    for tables, expected in ((positive, True), (negative, False)):
        system = original_system(data, tables)
        result = system.solve()
        assert result.passes == expected
        verify_certificate(system, result)
        assert phase_graph_system(data, tables, translations_only=True).solve().passes == expected
    moved = data.color_tables(positive)
    assert moved[0, 1, galois.identity, (0, 1), (1,)] == (0, 1)
    assert moved[0, 1, galois.identity, (1, 1), (1,)] == (1, 1)
    print("Nontrivial involution: diagonal Brauer restriction and swapped colors give matching graph and original-letter verdicts")


def histogram(a, b, c):
    return {(0,): a, (1,): b, (2,): c}


def conditional_marks(data, interactions):
    result = {}
    for i, j, h, a, b in data.table_keys():
        if (i, j) not in interactions:
            count = histogram(1, 0, 0)
        elif h != data.galois.identity:
            count = histogram(0, 1, 1)
        else:
            count = histogram(0, 3, 3) if a == (1,) and b == (1,) else histogram(4, 1, 1)
        result[i, j, h, a, b] = count
    return result


def check_conditional():
    tri = tuple(combinations(range(3), 2))
    groups = (BIT, BIT, BIT, TRIVIAL, TRIVIAL)
    split = split_data(groups, C3)
    for mask in range(8):
        active = {edge for k, edge in enumerate(tri) if mask & (1 << k)}
        system = conditional_system(split, conditional_marks(split, active))
        result = system.solve()
        assert result.passes == direct_bits(active) == (mask != 7)
        verify_certificate(system, result)

    action = tuple(identity_action(y, QUADRATIC) for y in groups)
    data = FiveSiteData(QUADRATIC, groups, action, dict.fromkeys(QUADRATIC.subgroups, C3))
    marks = conditional_marks(data, set(tri))
    # An actual quadratic action yields these marks: one rational letter
    # in each nonzero color, and free two-letter orbits in the residue.
    for i, j, h, a, b in data.table_keys():
        if h == QUADRATIC.identity:
            bottom = marks[i, j, h, a, b]
            top = marks[i, j, QUADRATIC.whole, a, b]
            assert all(bottom[c] >= top[c] and (bottom[c] - top[c]) % 2 == 0 for c in bottom)
    system = conditional_system(data, marks)
    witness = system.solve()
    assert witness.passes is False
    verify_certificate(system, witness)
    assert {r[2] for r in witness.certificate} == {QUADRATIC.identity}

    # Translation phases in a compatible singleton list recover hp:original.
    order_three = split_data((C3, C3, C3, TRIVIAL, TRIVIAL), C3)
    colors = {(i, j, h, a, b): ((a[0] * b[0] % 3 if (i, j) in tri else 0),)
              for i, j, h, a, b in order_three.table_keys()}
    assert decide_original(order_three, colors).passes
    assert decide_conditional(order_three, {k: {v: 1} for k, v in colors.items()}).passes
    print("Conditional phases: all eight interaction masks match a direct bit oracle; below-context subgroup detects the obstruction")


def check_hypotheses():
    data = split_data((AbelianGroup((4,)), TRIVIAL, TRIVIAL, TRIVIAL, TRIVIAL), C3)
    target = (0, 1)

    def examples(default, exceptional):
        return {(i, j, h, a, b): (exceptional if a == (3,) else default)
                if (i, j) == target else histogram(1, 0, 0) for i, j, h, a, b in data.table_keys()}

    zero = histogram(2, 2, 2)
    plus, minus = histogram(4, 1, 1), histogram(0, 3, 3)
    result = decide_conditional(data, examples(zero, zero))
    assert not result.passes and result.reason == "identically zero Fourier entry"
    cases = ((plus, zero, "mixed zero support"),
             (plus, histogram(6, 0, 0), "not a root of unity"),
             (plus, minus, "nonquadratic"))
    for a, b, reason in cases:
        result = decide_conditional(data, examples(a, b))
        assert result.passes is None and reason in result.reason
    print("Fourier hypotheses: exact zero obstruction, mixed support, non-root ratio, and nonquadratic phase distinguished")


def convolution(left, right):
    result = Counter()
    for (u, a), x in left.items():
        for (v, b), y in right.items():
            result[(u + v) % 3, (a + b) % 2] += x * y
    return result


def translate(hist, u, a):
    return Counter({((v + u) % 3, (b + a) % 2): n for (v, b), n in hist.items()})


def finite_witness():
    """An explicit difference of input forms in the split order-three example."""
    tri = set(combinations(range(3), 2))
    bit = tuple((0, 1) if i < 3 else (0,) for i in range(5))
    palette = tuple(product(range(3), range(2)))
    base = Counter(dict.fromkeys(palette, 3))
    perturbation = {(c, d): (2 if c == 0 else -1) * (1 if d == 0 else -1) for c, d in palette}

    def special(i, j, v, w):
        return (i, j) in tri and v == w == 1

    def input_list(i, j, v, w, sign):
        if special(i, j, v, w):
            return Counter({k: base[k] + sign * perturbation[k] for k in palette})
        return base

    def multiplier(i, j, a, b):
        counts = histogram(0, 3, 3) if a == b == 1 else histogram(4, 1, 1)
        if (i, j) not in tri:
            counts = histogram(1, 0, 0)
        return Counter({(c[0], 0): n for c, n in counts.items() if n})

    local = 0
    for i, j in PAIRS:
        for v, w, a, b in product(bit[i], bit[j], bit[i], bit[j]):
            original = convolution(multiplier(i, j, a, b), input_list(i, j, v, w, 1))
            moved = convolution(multiplier(i, j, a ^ v, b ^ w), input_list(i, j, v, w, -1))
            corrected = translate(moved, 0, (v * a if i < 3 else 0) - (w * b if j < 3 else 0))
            assert original == corrected
            local += 1
    # Rational facets permit independent bit flips. Each special list
    # must remain special, since it is nonuniform and translation
    # preserves uniformity. With flips ruled out, every special edge
    # demands an odd correction, impossible on the triangle.
    flips_checked = 0
    for flips in product((0, 1), repeat=3):
        same_mask = all(special(i, j, v, w) == special(i, j, v ^ flips[i], w ^ flips[j])
                        for i, j in tri for v, w in product((0, 1), repeat=2))
        assert same_mask == (flips == (0, 0, 0))
        flips_checked += 1
    possible = {a for u, a in palette if translate(input_list(0, 1, 1, 1, -1), u, a)
                == input_list(0, 1, 1, 1, 1)}
    assert possible == {1}
    assert not any(all((bits[i] - bits[j]) % 2 in possible for i, j in tri) for bits in product((0, 1), repeat=3))
    print(f"Explicit order-two loss with order-three colors: {local} product convolutions, {flips_checked} facet permutations, no input correction")


if __name__ == "__main__":
    check_modular()
    check_simultaneous()
    check_original()
    check_arbitrary_graph()
    check_restriction()
    check_conditional()
    check_hypotheses()
    finite_witness()
