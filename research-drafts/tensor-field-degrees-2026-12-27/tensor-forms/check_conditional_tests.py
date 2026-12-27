"""Independent exact checks of bounded conditional Fourier comparisons."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import sympy as sp

from conditional_tests import (
    EdgeData, LocalPermutation, MatrixPair, VertexData,
    compare_level, edge_basis, evaluate_level, largest_auxiliary_support, local_permutations, project_basis,
    split_data, split_level, verify_shifts,
)
from higher_phases import AbelianGroup, FiveSiteData, GaloisGroup, decide_conditional
from phase_models import Cyclotomic, Graph


def dense_basis(lt, rt, nl, nr, table, active):
    variables = tuple(product(range(2), range(nl), range(nr)))
    index = {key: i for i, key in enumerate(variables)}
    rows = []
    for (a, x, b, y), (c, z, d, w) in product(lt, rt):
        row = [0] * len(variables)
        row[index[0, x, z]] += table[a][c]
        row[index[1, y, w]] -= table[b][d]
        rows.append(row)
    for key in set(variables) - set(active):
        row = [0] * len(variables)
        row[index[key]] = 1
        rows.append(row)
    return sp.Matrix(rows)


def check_bases():
    rng = Random(721)
    f = Cyclotomic(2)
    for _ in range(60):
        a, b, l, r = [rng.randrange(1, 4) for _ in range(4)]
        left = LocalPermutation(0, l, tuple(rng.sample(range(a * l), a * l))).transitions(a)
        right = LocalPermutation(1, r, tuple(rng.sample(range(b * r), b * r))).transitions(b)
        matrix = [[Fraction(rng.randrange(-2, 3), rng.randrange(1, 4)) for _ in range(b)] for _ in range(a)]
        variables = tuple(product(range(2), range(l), range(r)))
        active = frozenset(key for key in variables if rng.randrange(4))
        oracle = dense_basis(left, right, l, r, matrix, active)
        sparse = edge_basis(f, l, r, left, right, matrix, active=active)
        vectors = [sp.Matrix([q for side in (pair.left, pair.right) for row in side for q in row]) for pair in sparse]
        assert len(vectors) == len(variables) - oracle.rank()
        assert all(not any(oracle * v) for v in vectors)
        assert not vectors or sp.Matrix.hstack(*vectors).rank() == len(vectors)
    # Independent count of double-renaming classes for 2 letters, 2 states.
    size = 2
    names = ((0, 1, 2, 3), (1, 0, 3, 2))
    canon = {min(tuple(right[p[left[i]]] for i in range(4)) for left, right in product(names, repeat=2))
             for p in permutations(range(4))}
    assert {v.permutation for v in local_permutations(0, 2, 2) if v.size == size} == canon
    print("Local equations: 60 weighted-component bases match dense nullspaces with zeros; state-renaming quotient checked independently")


def check_auxiliary():
    variables = tuple("abcdefghi")
    equations = (("a", 1, "b", 2), ("b", 1, "a", 1), ("c", 1, "d", 1),
                 ("e", 0, "f", 1), ("g", 1, "h", 1))
    requirements = (("c", "a"), ("i", "f"), ("g", "e"))
    support = largest_auxiliary_support(variables, equations, requirements)
    assert support == frozenset("egh")
    # Independently enumerate supports and test proportional equations with
    # a domain containing a positive realization of the greatest support.
    possible = set()
    for values in product(range(3), repeat=len(variables)):
        point = dict(zip(variables, values))
        if all(a * point[u] == b * point[v] for u, a, v, b in equations) and all(
                not point[u] or point[v] for u, v in requirements):
            possible.update(k for k, value in point.items() if value)
    assert possible == support
    example = (MatrixPair(((1, 2), (3, 4)), ((5, 6), (7, 8))),)
    assert project_basis(example, (1,), (0,), (0,), (1,)) == (MatrixPair(((3,),), ((6,),)),)
    print("Auxiliary supports: inconsistent ratios and forced zeros propagate through nesting; the maximal support matches a finite oracle")


def brute_maps(arithmetic, vertices, edges):
    """Independent finite enumeration of the actual pi/delta variables."""
    labels = tuple(vertices)
    m = arithmetic.order
    choices = []
    for label in labels:
        d = vertices[label]
        palette = tuple(d.group.elements())
        choices.append(tuple(product(permutations(range(d.size)), product(palette, repeat=d.size))))
    for values in product(*choices):
        selected = dict(zip(labels, values))
        ok = True
        for (a, b, _), edge in edges.items():
            left, right = vertices[a], vertices[b]
            pi, delta = selected[a]
            rho, epsilon = selected[b]
            for x, y in product(range(left.size), range(right.size)):
                phase = left.group.pair(edge.source_character, delta[x], m)
                phase += right.group.pair(edge.target_character, epsilon[y], m)
                factor = arithmetic.roots[phase % m]
                if any(arithmetic.value(pair.left[x][y]) != factor * arithmetic.value(pair.right[pi[x]][rho[y]])
                       for pair in edge.matrices):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def make_tables(sizes, colors, nontrivial=None, *, size=1):
    matrices = {}
    for i, j in combinations(range(5), 2):
        for chi in colors.elements():
            matrices[i, j, chi] = tuple(tuple(size for _ in range(sizes[j])) for _ in range(sizes[i]))
    if nontrivial:
        matrices.update(nontrivial)
    return matrices


def check_triangle():
    sizes = (2, 2, 2, 1, 1)
    colors = AbelianGroup((2,))
    pairs = tuple(combinations(range(3), 2))
    triangle = {(*ij, (1,)): ((1, 1), (1, -1)) for ij in pairs}
    tables = make_tables(sizes, colors, triangle)
    first = split_data(sizes, colors, tables, 1)
    level1 = compare_level(*first)
    assert level1.passes and verify_shifts(*first, level1) and brute_maps(*first)

    labels = tuple(LocalPermutation(i, 2, (2, 3, 1, 0)) for i in range(3))
    data = split_data(sizes, colors, tables, 2, labels=labels)
    exact = compare_level(*data, witness=True)
    assert not exact.passes and not brute_maps(*data)
    assert exact.graph is not None and exact.values[0] != exact.values[1]
    assert evaluate_level(*data, exact.graph) == exact.values
    assert not split_level(sizes, colors, tables, 2).passes

    # Hand witness uses one edge per pair and its own feasible matrix;
    # the checker verifies both transition products without the solver.
    u = tuple(tuple((-1)**(x + z) for z in range(2)) for x in range(2))
    v = tuple(tuple(-w for w in row) for row in u)
    for i, j in pairs:
        for (a, x, b, y), (c, z, d, w) in product(labels[i].transitions(2), labels[j].transitions(2)):
            assert tables[i, j, (1,)][a][c] * u[x][z] == tables[i, j, (1,)][b][d] * v[y][w]
    assert sum(u[x][y] * u[x][z] * u[y][z] for x, y, z in product(range(2), repeat=3)) == 8
    assert sum(v[x][y] * v[x][z] * v[y][z] for x, y, z in product(range(2), repeat=3)) == -8
    galois = GaloisGroup(((0,),))
    facets = (colors,) * 3 + (AbelianGroup(),) * 2
    actions = tuple(({a: a for a in group.elements()},) for group in facets)
    quadratic = FiveSiteData(galois, facets, actions, {galois.whole: colors})
    for active in ({(0, 1)}, set(pairs)):
        marks = {(i, j, h, a, b): {(a[0] * b[0] if (i, j) in active else 0,): 1}
                 for i, j, h, a, b in quadratic.table_keys()}
        expected = len(active) == 1
        only = {(*ij, (1,)): triangle[*ij, (1,)] for ij in active}
        assert decide_conditional(quadratic, marks).passes == expected
        assert split_level(sizes, colors, make_tables(sizes, colors, only), 2).passes == expected
    print("Size separation: the full split level n=1 passes and n=2 fails; a three-vertex hand witness has sums 8 and -8")
    print("Split cross-check: quadratic Fourier tests agree at level two for both one interaction and the obstructed triangle")


def check_cyclotomic_and_orbit_interface():
    sizes = (2, 2, 1, 1, 1)
    colors = AbelianGroup((3,))
    tables = make_tables(sizes, colors, {(0, 1, (1,)): ((3, 0), (3, -3)),
                                       (0, 1, (2,)): ((3, 0), (3, -3))}, size=9)
    # This support is nonrectangular, and both character rows can come
    # from honest rational multiplicity lists with sum nine.
    for a, b in product(range(2), repeat=2):
        f = tables[0, 1, (1,)][a][b]
        counts = ((9 + 2 * f) // 3, (9 - f) // 3, (9 - f) // 3)
        assert min(counts) >= 0 and sum(counts) == 9
    data = split_data(sizes, colors, tables, 1)
    level = compare_level(*data)
    assert level.passes == brute_maps(*data)
    if level.passes:
        assert verify_shifts(*data, level)
    split = dict(tables)
    split[0, 1, (1,)] = ((0, 0), (0, 0))
    assert split_level(sizes, colors, split, 1).preliminary == (0, 1, (1,))

    arithmetic = Cyclotomic(4)
    local_group = AbelianGroup((4,))
    vertices = {j: VertexData(j, 1, local_group) for j in range(3)}
    edges = {}
    for j, k in combinations(range(3), 2):
        power = 2 if (j, k) == (0, 2) else 1
        matrices = MatrixPair((({power: 1},),), ((1,),))
        edges[j, k, "variant"] = EdgeData((matrices,), (1,), (3,))
    result = compare_level(arithmetic, vertices, edges)
    assert result.passes and verify_shifts(arithmetic, vertices, edges, result)
    assert brute_maps(arithmetic, vertices, edges)
    edges[0, 2, "variant"] = EdgeData((MatrixPair((({1: 1},),), ((1,),)),), (1,), (3,))
    fail = compare_level(arithmetic, vertices, edges)
    kind = ("variant", 0)
    balanced_graph = Graph((0, 1, 2), ((0, 1, kind), (1, 2, kind), *((0, 2, kind),) * 3))
    assert not fail.passes and evaluate_level(arithmetic, vertices, edges, balanced_graph) == (
        arithmetic.roots[1], arithmetic.roots[0])
    assert not brute_maps(arithmetic, vertices, edges)
    print("Nonrectangular support and zero Fourier entry checked; a supplied order-four character image gives both a shift and a certified failure")


if __name__ == "__main__":
    check_bases()
    check_auxiliary()
    check_triangle()
    check_cyclotomic_and_orbit_interface()
