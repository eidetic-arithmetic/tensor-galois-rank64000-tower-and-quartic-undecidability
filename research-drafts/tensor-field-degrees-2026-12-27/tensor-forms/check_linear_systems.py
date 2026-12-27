"""Exact, independent small-instance checks of the subgroup and rank test."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import sympy as sp

from linear_systems import LinearSystem, SubgroupTable, Term


ONE = (0,)
TRIVIAL = ((0,),)
T = Term


def cyclic_colors(order):
    return tuple(tuple((c + a) % order for a in range(order)) for c in range(order))


def single(coefficients, premises, conclusion, *, columns=2, variables=0, colors=TRIVIAL):
    return LinearSystem(columns=columns, variables=variables, identity=1,
                        tables={1: SubgroupTable((1,), ((1,),), colors, coefficients)},
                        premises=premises, conclusion=conclusion)


def all_subsets(items):
    items = tuple(items)
    return [frozenset(subset) for n in range(len(items) + 1) for subset in combinations(items, n)]


def slow_positive(matrix):
    """A x=0, x>0 iff -A1 has a nonnegative combination of independent columns."""
    if matrix.cols == 0:
        return True
    target = -matrix * sp.ones(matrix.cols, 1)
    if not any(target):
        return True
    for indices in all_subsets(range(matrix.cols))[1:]:
        part = matrix[:, sorted(indices)]
        if part.rank() != len(indices):
            continue
        try:
            values = part.gauss_jordan_solve(target)[0]
        except ValueError:
            continue
        if all(v >= 0 for v in values):
            return True
    return False


def explicit_oracle(system, subgroup, support):
    """Build each action on basis vectors literally, then test a nullspace."""
    active = sorted(support)
    table = system.tables[subgroup]
    colors = range(len(table.translations))
    augmented = []
    expanded = []
    for equation in (*system.premises, system.conclusion):
        # A sparse group-ring action by a signed collection of translates.
        images = [Counter() for _ in product(active, colors)]
        totals = Counter()
        for term in equation:
            if term.variable not in support:
                continue
            for (c, exponent), multiplicity in table.coefficients[term.coefficient].items():
                assert exponent == ()
                amount = term.sign * multiplicity
                totals[term.variable] += amount
                for a in colors:
                    index = active.index(term.variable) * len(colors) + a
                    images[index][table.translations[c][a]] += amount
        augmented.append([totals[i] for i in active])
        expanded.append([[image[b] for image in images] for b in colors])
    equations = len(system.premises)
    positivity = slow_positive(sp.Matrix(equations, len(active), sum(augmented[:-1], [])))
    width = len(active) * len(colors)
    a = sp.Matrix(equations * len(colors), width, sum(sum(expanded[:-1], []), []))
    b = sp.Matrix(len(colors), width, sum(expanded[-1], []))
    return positivity, any(any(b * vector) for vector in a.nullspace())


def exhaustive_supports(system):
    """Independent brute force over all subgroups and all masks, including invalid masks."""
    choices = all_subsets(range(system.columns))
    full = choices[-1]
    local = {(j, s): explicit_oracle(system, j, s)
             for j, s in product(system.tables, choices)}
    expected = set()
    profiles = 0
    for ambient, table in system.tables.items():
        union = None
        for values in product(choices, repeat=len(table.subgroups)):
            supports = dict(zip(table.subgroups, values))
            if supports[system.identity] != full:
                continue
            profiles += 1
            if any(not supports[j] <= supports[k]
                   for j in table.subgroups for k in system.tables[j].subgroups):
                continue
            if any(len({supports[j] for j in cls}) != 1 for cls in table.conjugacy):
                continue
            if not all(local[j, s][0] for j, s in supports.items()):
                continue
            if union is None:
                union = supports.copy()
            else:
                for j, support in supports.items():
                    union[j] |= support
            if local[ambient, supports[ambient]][1]:
                expected.add((ambient, frozenset(supports.items())))
        assert system.greatest_supports(ambient) == union
    actual = {(w.subgroup, frozenset(w.supports.items())) for w in system.witnesses()}
    assert actual == expected
    fast = system.counterexample()
    assert (fast is not None) == bool(expected)
    if fast is not None:
        assert (fast.subgroup, frozenset(fast.supports.items())) in expected
    return len(actual), profiles


def multiply(left, right, translations):
    result = Counter()
    for (a, p), l in left.items():
        for (b, q), r in right.items():
            result[translations[a][b], tuple(i + j for i, j in zip(p, q))] += l * r
    return {term: n for term, n in result.items() if n}


def check_colors():
    trivial = {(0, ()): 1}
    full = {(c, ()): 1 for c in range(3)}
    translations = cyclic_colors(3)
    coeffs = {"A": full, "I": trivial, "zero": {}}
    eq = (T(0, "A"), T(1, "A", -1))
    test = single(coeffs, (eq,), (T(0, "I"), T(1, "I", -1)), colors=translations)
    assert test.ranks(1, {0, 1}) == (1, 3)
    assert test.positive_support(1, {0, 1}) and not test.positive_support(1, {1})
    assert exhaustive_supports(test) == (1, 1)
    left, right = trivial, {(1, ()): 1}
    assert left != right and multiply(full, left, translations) == multiply(full, right, translations)
    assert single(coeffs, (eq,), eq, colors=translations).counterexample() is None
    impossible = ((T(0, "I"), T(1, "I")),)
    blocked = single(coeffs, impossible, (T(0, "I"),), colors=translations)
    assert blocked.ranks(1, {0, 1}) == (3, 6)
    assert blocked.counterexample() is None and blocked.positive_support(1, ())
    assert blocked.greatest_supports(1) is None
    assert exhaustive_supports(blocked) == (0, 1)
    vacuous = single(coeffs, ((T(1, "zero"),),), (T(0, "I"),), colors=translations)
    assert exhaustive_supports(vacuous) == (1, 1)
    no_variables = single({}, (), (), columns=0)
    assert no_variables.greatest_supports(1) == {1: frozenset()}
    assert exhaustive_supports(no_variables) == (0, 1)
    print("C3 colors: rank 1 -> 3 and actual convolution witness; empty, forced-positive and zero rows checked")


def group_data():
    group = tuple(permutations(range(3)))
    identity = group[0]

    def compose(g, h):
        return tuple(g[h[i]] for i in range(3))

    inverse = {g: next(h for h in group if compose(g, h) == identity) for g in group}
    subgroups = tuple(subset for subset in all_subsets(group)
                      if identity in subset and all(compose(g, h) in subset for g, h in product(subset, repeat=2)))

    def conjugate(g, j):
        return frozenset(compose(compose(g, h), inverse[g]) for h in j)

    def fixed_cosets(j, h):
        cosets = {frozenset(compose(g, k) for k in h) for g in group}
        return sum(all(frozenset(compose(t, g) for g in coset) == coset for t in j) for coset in cosets)

    def classes(h):
        return tuple(tuple(k for k in subgroups if k in orbit) for orbit in dict.fromkeys(
            frozenset(conjugate(g, j) for g in h) for j in subgroups if j <= h))

    return subgroups, fixed_cosets, classes


def check_subgroups():
    subgroups, fixed_cosets, classes = group_data()
    assert sorted(map(len, subgroups)) == [1, 2, 2, 2, 3, 6]
    identity, c2, c3, whole = [next(h for h in subgroups if len(h) == n) for n in (1, 2, 3, 6)]
    assert sorted(map(len, classes(whole))) == [1, 1, 1, 3]

    def system(tables, premises, conclusion):
        return LinearSystem(columns=2, variables=0, identity=identity, tables=tables,
                            premises=premises, conclusion=conclusion)

    def subgroup_tables(coefficients):
        return {h: SubgroupTable(tuple(j for j in subgroups if j <= h),
                                 classes(h), TRIVIAL, coefficients(h)) for h in subgroups}

    marks = {j: [fixed_cosets(j, h) for h in (identity, c2, c3, whole)] for j in subgroups}
    for j, (free, a, b, fixed) in marks.items():
        x, y = fixed + free, a + 2 * b
        assert a * x == a * y
        assert (x != y) == (len(j) in (3, 6))
    eq = (T(0, "A"), T(1, "A", -1))
    goal = (T(0, "I"), T(1, "I", -1))
    tables = subgroup_tables(lambda h: {"A": {(0, ()): marks[h][1]}, "I": {(0, ()): 1}})
    test = system(tables, (eq,), goal)
    witnesses = list(test.witnesses())
    assert {len(w.subgroup) for w in witnesses} == {3, 6}
    assert all(w.supports[c2] == frozenset({0, 1}) for w in witnesses if w.subgroup == whole)
    count, examined = exhaustive_supports(test)
    print(f"S3: compared all six subgroups and {examined} raw profiles; found {count} witnesses")
    print("S3: actual G/C2 products have equal marks for X=G/G+G/1 and Y=G/C2+2(G/C3)")

    random = Random(413)
    for _ in range(24):
        names = ("A", "B", "C", "D")
        weights = {name: [random.randrange(3) for _ in range(4)] for name in names}
        tables = subgroup_tables(lambda h: {
            name: {(0, ()): sum(a * b for a, b in zip(marks[h], weight))}
            for name, weight in weights.items()
        })
        premises = ((T(0, "A"), T(1, "B", -1)),)
        conclusion = (T(0, "C"), T(1, "D", -1))
        exhaustive_supports(system(tables, premises, conclusion))
    print("S3: 24 additional deterministic pairs of coefficient/conclusion tables matched the nullspace oracle")


def check_quadratic_colors():
    colors = cyclic_colors(3)
    neutral = {(0, ()): 1}
    regular = {(a, ()): 1 for a in range(3)}
    bottom = SubgroupTable((1,), ((1,),), colors, {"I": neutral, "A": regular})
    top = SubgroupTable((1, 2), ((1,), (2,)), TRIVIAL, {"I": neutral, "A": neutral})
    system = LinearSystem(columns=2, variables=0, identity=1, tables={1: bottom, 2: top},
                          premises=((T(0, "A"), T(1, "A", -1)),),
                          conclusion=(T(0, "I"), T(1, "I", -1)))
    assert [w.subgroup for w in system.witnesses()] == [1]
    assert exhaustive_supports(system) == (1, 5)

    # The involution swaps the two nonzero colors. A has its zero-color
    # point fixed. Both X and Y are free orbits with their displayed colors.
    a = ((0, 1, 2), (0, 2, 1))
    x = ((0, 0), (1, 0))
    y = ((1, 2), (1, 0))

    def fixed_color_lists(left, right):
        lcolors, lperm = left
        rcolors, rperm = right
        lists = tuple(Counter(colors[lcolors[i]][rcolors[j]]
                              for i, j in product(range(len(lcolors)), range(len(rcolors)))
                              if i == p[i] and j == q[j])
                      for p, q in ((tuple(range(len(lcolors))), tuple(range(len(rcolors)))), (lperm, rperm)))
        return lists

    for labels, involution in (a, x, y):
        assert all(labels[involution[i]] == -c % 3 for i, c in enumerate(labels))
    assert fixed_color_lists(a, x) == fixed_color_lists(a, y) == (Counter({0: 2, 1: 2, 2: 2}), Counter())
    assert Counter(x[0]) != Counter(y[0])
    print("Quadratic action: nontrivial color transport, two local color groups, and an explicit colored-orbit witness")


def check_missed_support():
    two = {(0, ()): 2}
    unit = {(0, ()): 1}
    # A is the free orbit and B is two fixed points.
    bottom = SubgroupTable((1,), ((1,),), TRIVIAL, {"I": unit, "A": two, "B": two})
    top = SubgroupTable((1, 2), ((1,), (2,)), TRIVIAL, {"I": unit, "A": {}, "B": two})
    premise = (T(0, "A"), T(1, "B", -1))
    options = dict(columns=2, variables=0, identity=1, tables={1: bottom, 2: top},
                   conclusion=(T(0, "I"), T(1, "I", -1)))
    witness = LinearSystem(**options, premises=(premise,))
    assert not witness.positive_support(2, {0, 1})
    assert witness.greatest_supports(2) == {1: frozenset({0, 1}), 2: frozenset({0})}
    assert exhaustive_supports(witness) == (1, 5)

    def reject_enumeration():
        raise AssertionError("fast search called exhaustive profile enumeration")

    witness.witnesses = reject_enumeration
    found = witness.counterexample()
    assert found.subgroup == 2 and (found.premise_rank, found.extended_rank) == (0, 1)
    # X = B and Y = A satisfies the premise by commutativity.
    marks_a, marks_b = (2, 0), (2, 2)

    def product_mark(left, right):
        return tuple(a * b for a, b in zip(left, right))

    assert product_mark(marks_a, marks_b) == product_mark(marks_b, marks_a) == (4, 0)
    assert marks_b != marks_a

    other = (T(0, "B"), T(1, "A", -1))
    empty = LinearSystem(**options, premises=(premise, other))
    assert empty.greatest_supports(2) == {1: frozenset({0, 1}), 2: frozenset()}
    assert exhaustive_supports(empty) == (0, 5)
    print("Greatest support: matched exhaustive unions and verdicts; found the proper-support witness and accepted an empty top support")


def check_laurent():
    coeffs = {"I": {(0, ONE): 1}, "x": {(0, (1,)): 1},
              "x2": {(0, (2,)): 1}, "many": {(0, ONE): 1, (0, (2,)): 1}}
    premise = (T(0, "many"), T(0, "x", -1), T(1, "I", -1))
    goal = (T(0, "I"), T(1, "I", -1))
    system = single(coeffs, (premise,), goal, variables=1)
    x = {(0, ONE): 1, (0, (1,)): 1}
    y = {(0, ONE): 1, (0, (3,)): 1}
    left = multiply(coeffs["many"], x, TRIVIAL)
    right = Counter(multiply(coeffs["x"], x, TRIVIAL)) + Counter(y)
    assert left == right and x != y
    assert system.positive_support(1, {0, 1}) and not system.positive_support(1, {0})
    assert system.ranks(1, {0, 1}) == (1, 2) and system.counterexample() is not None
    print("Laurent: signed recurrence is feasible via X=1+x, Y=1+x^3; rank 1 -> 2")

    zero, high = (0, 0), (-17, 9)
    coeffs = {"I": {(0, zero): 1}, "shift": {(0, high): 1}}
    shift = (T(0, "shift"), T(1, "I", -1))
    system = single(coeffs, (shift,), goal, variables=2)
    assert system.matrices(1).positive_rows == ({(0, high): 1, (1, zero): -1},)
    assert system.positive_support(1, {0, 1}) and system.counterexample() is not None
    impossible = single(coeffs, ((T(0, "shift"), T(1, "I")),), goal, variables=2)
    assert impossible.ranks(1, {0, 1}) == (1, 2) and impossible.counterexample() is None
    print("Laurent: exponent (-17, 9) survives pass-through; rank alone gives a false positive")

    colors = cyclic_colors(2)
    coeffs["A"] = {(0, high): 1, (1, high): 1}
    normalized_goal = (T(0, "I"), T(1, "I", -1))
    system = single(coeffs, ((T(0, "A"), T(1, "A", -1)),), normalized_goal,
                    variables=2, colors=colors)
    assert system.ranks(1, {0, 1}) == (1, 2) and system.counterexample() is not None
    left = {(0, zero): 1}
    right = {(1, zero): 1}
    assert left != right and multiply(coeffs["A"], left, colors) == multiply(coeffs["A"], right, colors)
    print("C2 with Laurent shift: expanded colored rank increases despite equal uncolored support")


def check_validation():
    def reject(call):
        try:
            call()
        except ValueError:
            return
        raise AssertionError("malformed table accepted")

    reject(lambda: single({"I": {(0, (1,)): 1}}, (), (T(0, "I"),)))
    reject(lambda: single({"I": {(0, ()): 1}}, (), (T(0, "I"),), colors=((0, 1), (1, 1))))
    reject(lambda: LinearSystem(columns=2, variables=0, identity=1,
                                tables={1: SubgroupTable((1,), ((1,), (1,)), TRIVIAL, {})},
                                premises=(), conclusion=()))
    print("Malformed monomial, translation and conjugacy inputs rejected")


if __name__ == "__main__":
    check_colors()
    check_subgroups()
    check_quadratic_colors()
    check_missed_support()
    check_laurent()
    check_validation()
