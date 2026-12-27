"""Independent exact replays for the typed marking product and line bound."""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from random import Random

from sympy import Matrix, eye, kronecker_product, zeros
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix

from marking_product import MarkingProblem, lattice_contains, lattice_intersection, smith_factors


def pure_column(vectors):
    return Matrix([prod(word) for word in product(*vectors)])


def brute_product(shape, ranks, systems, demands):
    """Assign a label to every position and expand coordinates directly."""
    dimension = prod(ranks[kind] for kind in shape)
    standard = {kind: tuple(map(tuple, eye(rank).tolist())) for kind, rank in ranks.items()}
    columns = []
    for labels in product(range(-1, len(systems)), repeat=len(shape)):
        if tuple(labels.count(i) for i in range(len(systems))) != tuple(demands):
            continue
        options = [standard[kind] if i == -1 else systems[i].get(kind, ())
                   for kind, i in zip(shape, labels)]
        columns.extend(pure_column(term) for term in product(*options))
    return hermite_normal_form(Matrix.hstack(zeros(dimension, 0), *columns))


def quotient_equations(shape, ranks, systems, subset, demand):
    """Kill the chosen sum at enough positions to detect the filtration cut."""
    dimension = prod(ranks[kind] for kind in shape)
    if demand == 0:
        return zeros(0, dimension)
    if demand > len(shape):
        return eye(dimension)
    identity = {kind: eye(rank) for kind, rank in ranks.items()}
    quotient = {}
    for kind, rank in ranks.items():
        generators = [v for i in subset for v in systems[i].get(kind, ())]
        annihilator = Matrix(len(generators), rank, [x for v in generators for x in v]).nullspace()
        quotient[kind] = Matrix.hstack(zeros(rank, 0), *annihilator).T

    equations = [zeros(0, dimension)]
    for selected in combinations(range(len(shape)), len(shape) - demand + 1):
        maps = [quotient[kind] if j in selected else identity[kind] for j, kind in enumerate(shape)]
        if all(mapping.rows for mapping in maps):
            equations.append(kronecker_product(*maps))
    return Matrix.vstack(*equations)


def check_split(shape, ranks, systems, demands):
    problem = MarkingProblem(shape, ranks, systems, demands)
    assert problem.sums_split(), (shape, systems, demands)
    marked = problem.product()
    assert marked == brute_product(shape, ranks, systems, demands), (shape, systems, demands)
    assert smith_factors(marked) == (1,) * marked.cols, (shape, systems, demands)
    assert marked == problem.marginals(), (shape, systems, demands)

    # Each split cut is the integral kernel of its quotient tests. Stacking
    # them gives an independent equality check via inclusion and rank once
    # the marked lattice is known to be saturated.
    stacks = [zeros(0, problem.dimension)]
    for subset in problem.subsets():
        demand = sum(demands[i] for i in subset)
        equations = quotient_equations(shape, ranks, systems, subset, demand)
        cut = problem.cut(subset)
        assert equations * cut == zeros(equations.rows, cut.cols), subset
        assert cut.cols == problem.dimension - DomainMatrix.from_Matrix(equations).rank(), subset
        assert smith_factors(cut) == (1,) * cut.cols, subset
        stacks.append(equations)
    constraints = Matrix.vstack(*stacks)
    assert constraints * marked == zeros(constraints.rows, marked.cols)
    assert marked.cols == problem.dimension - DomainMatrix.from_Matrix(constraints).rank()


def merger(labels):
    """Kernel generators for a merger of basis letters; None means deletion."""
    representatives = {}
    vectors = []
    for j, label in enumerate(labels):
        if label is None or label in representatives:
            vector = [0] * len(labels)
            vector[j] = 1
            if label is not None:
                vector[representatives[label]] = -1
            vectors.append(tuple(vector))
        else:
            representatives[label] = j
    return tuple(vectors)


def split_cases():
    x = {"x": 3}
    typed = {"x": 3, "y": 2, "z": 0}
    mixed = (
        {"x": merger((0, 0, 1)), "y": merger((None, 1))},
        {"x": merger((0, 1, 0)), "y": merger((0, 0))},
        {"x": merger((0, 1, 1))},
    )
    oblique = ({"x": ((1, 2, -1), (0, 1, 3))}, {"x": ((0, 1, 3), (0, 0, 1))})
    explicit = [
        ("", {}, (), ()),
        ("", typed, mixed, (0, 0, 0)),
        ("", typed, mixed, (0, 1, 0)),
        ("xz", typed, mixed, (1, 1, 0)),
        ("xy", typed, ({},), (1,)),
        ("xy", typed, ({},), (0,)),
        ("xy", typed, (), ()),
        ("xyx", typed, mixed, (1, 1, 1)),
        ("yxx", typed, mixed, (2, 0, 1)),
        ("yxyx", typed, mixed, (0, 2, 1)),
        ("yyy", typed, mixed, (1, 0, 2)),
        ("xx", x, oblique, (1, 1)),
        ("xxx", x, oblique + (oblique[0],), (1, 0, 2)),
        ("xx", x, ({"x": ((2, 0, 0), (3, 0, 0))},), (1,)),
    ]
    for args in explicit:
        check_split(*args)

    partitions = ((0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0))
    exhaustive = 0
    for readings in combinations_with_replacement(partitions, 3):
        systems = tuple({"x": merger(labels)} for labels in readings)
        for demand in ((1, 1, 1), (2, 1, 0), (0, 1, 0)):
            check_split("xxx", x, systems, demand)
            exhaustive += 1

    rng = Random(3501)
    for _ in range(24):
        shape = "".join(rng.choices("xy", k=rng.randrange(1, 4)))
        systems = tuple(
            {kind: merger(tuple(rng.choice((None, 0, 1, 2)) for _ in range(typed[kind])))
             for kind in "xy"}
            for _ in range(3)
        )
        demands = rng.choice(((1, 1, 1), (2, 0, 1), (0, 1, 1), (1, 0, 0)))
        check_split(shape, typed, systems, demands)
    print(f"{len(explicit)} edge cases, {exhaustive} partition cases and 24 seeded typed cases agree integrally")


def split_hypothesis():
    two_lines = ({"x": [(1, 0)]}, {"x": [(1, 2)]})
    example = MarkingProblem("xx", {"x": 2}, two_lines, (1, 1))
    marked = example.product()
    assert not example.sums_split()
    assert all(smith_factors(example.systems[i]["x"]) == (1,) for i in (0, 1))
    assert smith_factors(marked) == (1, 2)
    assert marked == example.marginals()
    wedge = Matrix([0, 1, -1, 0])
    for i in (0, 1):
        assert lattice_contains(example.cut((i,)), wedge)
    assert lattice_contains(marked, 2 * wedge)
    assert not lattice_contains(marked, wedge)
    print("primitive lines (1,0), (1,2) give Smith factors (1,2); the wedge defeats threshold 1")

    example = MarkingProblem("xx", {"x": 1}, ({"x": [(2,)]}, {"x": [(4,)]}), (1, 1))
    assert not example.sums_split()
    assert example.product() == Matrix([[8]])
    assert example.marginals() == Matrix([[4]])
    print("rank-one lattices 2Z and 4Z give product 8Z and subset-cut intersection 4Z")

    vectors = ((1, 2), (1, 4), (1, 0))
    example = MarkingProblem("xxx", {"x": 2}, ({"x": (v,)} for v in vectors), (1, 1, 1))
    assert not example.sums_split()
    assert all(smith_factors(system["x"]) == (1,) for system in example.systems)
    marked, marginals = example.product(), example.marginals()
    witness = Matrix([0, 0, 0, 4, 0, -4, 0, 0])
    assert lattice_contains(marginals, marked)
    assert all(lattice_contains(example.cut(subset), witness) for subset in example.subsets())
    assert lattice_contains(marginals, witness)
    assert not lattice_contains(marked, witness)
    assert all(coefficient % 8 == 0 for coefficient in marked[3, :])
    assert smith_factors(marked) == (1, 2, 2, 8, 8)
    assert smith_factors(marginals) == (1, 2, 2, 4, 4)
    print("primitive lines (1,2), (1,4), (1,0) give product of index 4 in the subset-cut intersection")


def wedge(vectors):
    result = zeros(len(vectors[0]) ** len(vectors), 1)
    for order in permutations(range(len(vectors))):
        sign = (-1) ** sum(i > j for i, j in combinations(order, 2))
        result += sign * pure_column([vectors[i] for i in order])
    return result


def singleton_intersection(shape, rank, systems, depth):
    problem = MarkingProblem(shape, {"x": rank}, systems, (depth,) * len(systems))
    result = eye(problem.dimension)
    for i in range(len(systems)):
        result = lattice_intersection(result, problem.cut((i,)))
    return result


def sharp_bounds():
    a, b, c = (1, 0), (0, 1), (1, 1)
    cases = (
        ((a,), (3,), (0,), (a,), 3),
        ((a, b), (1, 2), (1,), (b,), 2),
        ((a, b, c), (1, 1, 1), (0, 1, 2), (a, b), 2),
        ((a, b, c), (2, 2, 1), (0, 1, 2), (a, b), 3),
        ((a, a, b), (1, 1, 1), (0, 1), (a,), 2),
        ((a, b, c), (0, 0, 0), (), (), 0),
    )
    upper_checks = 0
    lower_checks = 0
    for vectors, demands, critical, wedge_basis, threshold in cases:
        systems = tuple({"x": (v,)} for v in vectors)
        dims = {"x": len(vectors[0])}
        empty = MarkingProblem("", dims, systems, demands)
        assert empty.sums_split()
        bounds = {}
        for subset in empty.subsets():
            rank = Matrix([vectors[i] for i in subset]).rank()
            bounds[subset] = (sum(demands[i] for i in subset) + rank - 1) // rank
        assert threshold == max(bounds.values())
        for length in range(5):
            shape = "x" * length
            marked = MarkingProblem(shape, dims, systems, demands).product()
            depth = singleton_intersection(shape, dims["x"], systems, threshold)
            assert lattice_contains(marked, depth), (vectors, demands, length)
            upper_checks += 1

        # A failed inclusion at N = threshold - 1 also fails at all smaller
        # depths. Append pure factors for the lines outside the critical set.
        if threshold:
            depth = threshold - 1
            factors = [wedge(wedge_basis)] * depth
            factors.extend(Matrix(v) for i, v in enumerate(vectors) if i not in critical for _ in range(depth))
            witness = kronecker_product(*factors) if factors else Matrix([[1]])
            slots = depth * (len(wedge_basis) + len(vectors) - len(critical))
            shape = "x" * slots
            problem = MarkingProblem(shape, dims, systems, demands)
            assert lattice_contains(singleton_intersection(shape, dims["x"], systems, depth), witness)
            assert not lattice_contains(problem.cut(critical), witness)
            assert not lattice_contains(problem.product(), witness)
            lower_checks += 1
    print(f"{upper_checks} upper inclusions through length four and {lower_checks} sharp exterior witnesses")


if __name__ == "__main__":
    split_cases()
    split_hypothesis()
    sharp_bounds()
