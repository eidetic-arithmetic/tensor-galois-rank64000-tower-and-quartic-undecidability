"""Small independent chart oracles and exact finite word witnesses."""

from collections import Counter
from itertools import product
from random import Random

from check_d8 import signed_line
from word_charts import (
    Arrow, Diagram, FiniteObstruction, check_hypotheses, count_obstruction,
    decide_words, finite_obstructions, finite_solutions, monodromies, ordinary_at_length,
    subset_charts, verify_count_obstruction, verify_finite_obstruction,
    verify_words,
)


def labelled_charts(diagram, rank):
    """Literal labelled surjections for an independent finite oracle."""
    adjacency = {(i, q): set() for i, n in enumerate(diagram.sizes)
                 for q in product(range(rank), repeat=n) if len(set(q)) == rank}
    for arrow in diagram.arrows:
        for j, q in adjacency:
            if j != arrow.target:
                continue
            u, v = (arrow.source, tuple(q[a] for a in arrow.images)), (j, q)
            adjacency[u].add(v)
            adjacency[v].add(u)
    seen = set()
    for start in adjacency:
        if start in seen:
            continue
        reached = [start]
        seen.add(start)
        for u in reached:
            for v in adjacency[u] - seen:
                reached.append(v)
                seen.add(v)
        yield frozenset(reached)


def labelled_monodromy(chart):
    types = set()
    for i, q in chart:
        relation = tuple(a == b for a, b in product(q, repeat=2))
        if (i, relation) in types:
            return True
        types.add((i, relation))
    return False


def replay_loop(diagram, witness):
    i, q = witness.vertex, witness.partition
    for e, forward in witness.path:
        arrow = diagram.arrows[e]
        if forward:
            assert i == arrow.source
            values = {b: q[a] for a, b in enumerate(arrow.images)}
            assert all(values[b] == q[a] for a, b in enumerate(arrow.images))
            q = tuple(values[b] for b in range(diagram.sizes[arrow.target]))
            i = arrow.target
        else:
            assert i == arrow.target
            q = tuple(q[b] for b in arrow.images)
            i = arrow.source
    inverse = tuple(witness.permutation.index(j) for j in range(len(witness.permutation)))
    assert i == witness.vertex and q == tuple(inverse[c] for c in witness.partition)


def check_graph_oracle():
    rng = Random(729)
    for _ in range(35):
        sizes = tuple(rng.randrange(1, 5) for _ in range(3))
        arrows = []
        for _ in range(5):
            i, j = rng.choice([(i, j) for i, j in product(range(3), repeat=2) if sizes[i] >= sizes[j]])
            images = [*range(sizes[j]), *(rng.randrange(sizes[j]) for _ in range(sizes[i] - sizes[j]))]
            rng.shuffle(images)
            arrows.append(Arrow(i, j, tuple(images)))
        diagram = Diagram(sizes, tuple(arrows))
        literal = {frozenset((i, sum(1 << x for x, y in enumerate(q) if y == 1)) for i, q in chart)
                   for chart in labelled_charts(diagram, 2)}
        assert literal == {frozenset(chart.vertices) for chart in subset_charts(diagram)}
        expected = any(labelled_monodromy(chart) for k in range(2, max(sizes) + 1)
                       for chart in labelled_charts(diagram, k))
        loops = tuple(monodromies(diagram))
        assert expected == bool(loops)
        for witness in loops:
            replay_loop(diagram, witness)
    print("Chart oracle: 35 seeded diagrams match literal labelled binary charts and monodromy at every rank")


def table_diagram(rows, values):
    n = len(rows[0][0])
    vertices = (*map(len, rows), *((values,) * n))
    arrows = tuple(Arrow(a, len(rows) + i, tuple(row[i] for row in part))
                   for a, part in enumerate(rows) for i in range(n))
    return Diagram(vertices, arrows)


def parity_diagram(dummy=False):
    rows = tuple(tuple(row for row in product((0, 1), repeat=3) if sum(row) % 2 == r)
                 for r in (0, 1))
    if dummy:
        rows = tuple((*part, (2, 2, 2)) for part in rows)
    return table_diagram(rows, 3 if dummy else 2)


def check_decisions():
    solid = parity_diagram()
    hypotheses = check_hypotheses(solid)
    assert hypotheses.trivial_transport and hypotheses.sections
    decision = decide_words(solid)
    assert decision.passes is False and verify_count_obstruction(solid, decision.obstruction)

    nested = parity_diagram(dummy=True)
    hypotheses = check_hypotheses(nested)
    assert hypotheses.trivial_transport and hypotheses.sections is False and hypotheses.bad_charts
    problem = nested
    for chart in hypotheses.bad_charts:
        problem = chart.fiber(problem)
    assert verify_count_obstruction(problem, hypotheses.obstruction)
    assert decide_words(nested).passes is True
    # Row projections distinguish different binary coordinates but
    # have the same proper binary coarsening separating their dummy.
    first, second = nested.arrows[:2]
    assert first.images != second.images
    assert tuple(x == 2 for x in first.images) == tuple(x == 2 for x in second.images)
    assert ((0, 15), (1, 15)) == tuple((i, m) for i, m in hypotheses.bad_charts[0].vertices if i < 2)

    first = ((1, 1, 0), (1, 1, 1), (0, 0, 1))
    second = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (0, 1, 0), (1, 0, 0))
    positive = table_diagram((first, second), 2)
    assert ordinary_at_length(positive, 1) is None
    assert ordinary_at_length(positive, 2) is None
    assert ordinary_at_length(positive, 3) is not None
    hypotheses = check_hypotheses(positive)
    assert hypotheses.trivial_transport and hypotheses.sections
    solution = decide_words(positive)
    assert solution.passes and verify_words(positive, solution.words)
    assert max(map(len, solution.words)) == 3
    good_nested = table_diagram(((*first, (2, 2, 2)), (*second, (2, 2, 2))), 3)
    good = check_hypotheses(good_nested)
    assert good.trivial_transport and good.sections
    # For row 0, the (0,1) position graph has three components,
    # whereas (0,2) connects the three nondummy incidences and leaves
    # the dummy alone. The associated distinct readings at row 0 have
    # a proper common coarsening, outside rw:test's first hypothesis.
    assert {r[:2] for r in first} == {(0, 0), (1, 1)}
    assert {(r[0], r[2]) for r in first} == {(1, 0), (1, 1), (0, 1)}
    print("Decisions: covered parity obstruction, bad nested fiber with a global dummy, and a length-three solution without a letter")
    print("Covered nested example: two distinct readings share a proper coarsening, with every chart admitting a section")


def check_transport():
    swap = Diagram((3,), (Arrow(0, 0, (1, 0, 2)),))
    result = check_hypotheses(swap)
    assert not result.trivial_transport and not result.sections and len(result.bad_charts) == 1
    assert verify_count_obstruction(result.bad_charts[0].fiber(swap), result.obstruction)
    assert decide_words(swap).words == ((2,),)
    full = Diagram((3,), (Arrow(0, 0, (1, 2, 0)),))
    result = check_hypotheses(full)
    assert not result.trivial_transport and result.sections
    assert verify_count_obstruction(full, result.obstruction)
    assert result.obstruction.modulus == 3 and not decide_words(full).passes
    cycle4 = Diagram((4,), (Arrow(0, 0, (1, 2, 3, 0)),))
    result = check_hypotheses(cycle4)
    assert not result.trivial_transport and not result.sections
    problem = cycle4
    for chart in result.bad_charts:
        problem = chart.fiber(problem)
    assert verify_count_obstruction(problem, result.obstruction)
    print("Transport: a proper cycle kills its subset fiber, a full prime cycle kills the global word alone, and a four-cycle gives a bad chart")


def check_finite_groups():
    binary_swap = Diagram((2,), (Arrow(0, 0, (1, 0)),))
    tests = finite_obstructions(binary_swap)
    assert next(tests) is None
    perm_certificate = next(tests)
    assert perm_certificate.degree == 2 and verify_finite_obstruction(binary_swap, perm_certificate)

    alphabet = tuple(product((0, 1), repeat=3))

    def multiply(g, h):
        a, b, c = g
        x, y, z = h
        return a ^ x, b ^ y, c ^ z ^ (a & y)

    regular = tuple(tuple(alphabet.index(multiply(g, h)) for h in alphabet) for g in alphabet)
    rows = [[], []]
    bits = tuple(product((0, 1), repeat=5))
    for x, z in product(bits, repeat=2):
        y = tuple(x[(i - 1) % 5] ^ x[(i + 1) % 5] for i in range(5))
        q = sum(x[i] * x[(i + 1) % 5] for i in range(5)) % 2
        rows[(sum(z) - q) % 2].append(tuple(alphabet.index(a) for a in zip(x, y, z)))
    first, second = map(set, rows)
    assert len(first) == len(second) == 512 and not first & second
    assert all(tuple(regular[a][b] for a, b in zip(r, s)) in first
               for r, s in product(first, repeat=2))
    shift = alphabet.index((0, 0, 1))
    assert {tuple(regular[shift][a] if i == 0 else a for i, a in enumerate(row)) for row in first} == second
    diagram = table_diagram(rows, 8)
    readings = (regular,) * len(diagram.arrows)
    # A separate signed-weight construction supplies an exact integer
    # solution of the marginal equations. Replay its full eight-color
    # counts directly, without a wide Smith decomposition.
    weights = [signed_line(0, d, {tuple(alphabet[a] for a in row) for row in part})
               for d, part in enumerate(rows)]
    for w in weights:
        assert sum(w.values()) == 1
    assert any(n < 0 for w in weights for n in w.values())
    for i in range(5):
        expected = Counter({(0, 0, int(i == 0)): 1})
        for w in weights:
            counts = Counter()
            for row, n in w.items():
                counts[row[i]] += n
            assert counts == expected
    witness = FiniteObstruction(8, readings)
    assert verify_finite_obstruction(diagram, witness)
    assert finite_solutions(table_diagram((rows[0], rows[0]), 8), 8, readings) is not None
    print("Nonabelian finite witness: disjoint D8 cosets with 512 rows each, consistent signed counts, and failed exact product readings")


if __name__ == "__main__":
    check_graph_oracle()
    check_decisions()
    check_transport()
    check_finite_groups()
