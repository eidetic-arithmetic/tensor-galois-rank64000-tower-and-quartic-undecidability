"""Exact checks for comparisons.py. Run with leancap-run python3 -B."""

from itertools import product

import sympy as sp
from sympy.polys.matrices import DomainMatrix

from comparisons import (
    TensorComparison,
    build_algebra,
    extract_comparison,
    extract_isomorphism,
    lift_comparison,
    lift_isomorphism,
)


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def expect_rejected(operation, label):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError(label)


def exact(matrix):
    return sp.ImmutableMatrix(matrix.applyfunc(sp.expand))


def sparse(values):
    return {index: value for index, value in enumerate(values) if value != 0}


def combine(terms):
    result = {}
    for index, coefficient in terms:
        result[index] = result.get(index, 0) + coefficient
    return {index: sp.expand(c) for index, c in result.items() if sp.expand(c) != 0}


def multiply(table, left, right):
    return combine((l, a * b * c) for i, a in left.items() for j, b in right.items()
                   for l, c in table.get((i, j), {}).items())


def travel_table(original):
    """Reference: concatenate labelled paths and then apply the path quotients."""
    n = len(original)
    labels = [((v,), 0) for v in ("0", "1", "2", "a1", "b1", "a2", "b2")]
    blocks = [("01", n + 1), ("12", n + 1)]
    for i in ("1", "2"):
        blocks.extend([((i, f"a{i}"), 1), ((i, f"b{i}"), 2)])
    blocks.append(("012", n + 1))
    for i in (1, 2):
        blocks.extend([((str(i - 1), str(i), f"a{i}"), n),
                       ((str(i - 1), str(i), f"b{i}"), 2)])
    for path, dimension in blocks:
        labels.extend((tuple(path), a) for a in range(dimension))
    index = {label: j for j, label in enumerate(labels)}
    expected = {}
    for (i, (before, a)), (j, (after, b)) in product(enumerate(labels), repeat=2):
        if before[-1] != after[0]:
            continue
        path = before + after[1:]
        if len(path) > 3:
            continue
        if len(before) == 1:
            terms = {b: sp.Integer(1)}
        elif len(after) == 1:
            terms = {a: sp.Integer(1)}
        elif path == ("0", "1", "2"):
            if a * b == 0:
                terms = {a + b: sp.Integer(1)}
            else:
                terms = {l + 1: sp.sympify(c) for l, c in enumerate(original[a - 1][b - 1]) if c != 0}
        elif path[-1].startswith("a"):
            terms = {a - 1: sp.Integer(1)} if a > 0 else {}
        else:
            terms = {b: sp.Integer(1)} if a == 0 else {}
        if terms:
            expected[i, j] = {index[path, label]: coefficient for label, coefficient in terms.items()}
    return expected, labels


def sparse_rank(rows, shape):
    converted = {i: {j: sp.QQ.convert(value) for j, value in row.items() if value != 0}
                 for i, row in rows.items()}
    return DomainMatrix(converted, shape, sp.QQ).rank()


def tensor_ranks(tensor, dimension):
    result = []
    for site in range(3):
        rows = {}
        for index, coefficient in tensor.items():
            a, b = (index[j] for j in range(3) if j != site)
            rows.setdefault(index[site], {})[a * dimension + b] = coefficient
        result.append(sparse_rank(rows, (dimension, dimension**2)))
    return result


def centroid_dimension(table, dimension):
    """Solve all three centroid identities by sparse linear equations."""
    d = dimension
    rows = {}

    def add(site, i, j, l, variable, coefficient):
        row = rows.setdefault(((site * d + i) * d + j) * d + l, {})
        row[variable] = row.get(variable, 0) + coefficient

    for (i, j), output in table.items():
        for p, coefficient in output.items():
            for l in range(d):
                add(0, i, j, l, (2 * d + l) * d + p, -coefficient)
                add(1, i, j, l, (2 * d + l) * d + p, -coefficient)
            for q in range(d):
                add(0, q, j, p, i * d + q, coefficient)
                add(1, i, q, p, (d + j) * d + q, coefficient)
    return 3 * d**2 - sparse_rank(rows, (2 * d**3, 3 * d**2))


def check_algebra(original, name):
    algebra = build_algebra(original)
    reference, labels = travel_table(original)
    d = 5 * len(original) + 20
    require(len(labels) == d == algebra.dimension, "dimension formula")
    require(reference == algebra.products, "path concatenation gives the complete product table")
    require(algebra.sparse_tensor() == {(i, j, k): c for (i, j), row in reference.items()
                                       for k, c in row.items()}, "multiplication tensor slots")
    units = [{i: 1} for i in range(d)]
    identity = {i: 1 for i in range(7)}
    for i, unit in enumerate(units):
        require(multiply(reference, identity, unit) == multiply(reference, unit, identity) == unit,
                "two-sided unit")
        for j in range(d):
            if i < 7 and j < 7:
                require(reference.get((i, j), {}) == (unit if i == j else {}), "split quotient vertices")
            else:
                require(all(k >= 7 for k in reference.get((i, j), {})), "radical ideal")
    for i, j, k in product(range(d), repeat=3):
        left = multiply(reference, reference.get((i, j), {}), units[k])
        right = multiply(reference, units[i], reference.get((j, k), {}))
        require(left == right, "associativity on every basis triple")
        if min(i, j, k) >= 7:
            require(not left, "radical cube vanishes")
    square_columns = [row for (i, j), row in reference.items() if i >= 7 and j >= 7]
    square_dimension = sparse_rank(dict(enumerate(square_columns)), (len(square_columns), d))
    expected_square = 3 * len(original) + 5
    require(square_dimension == expected_square, "radical square dimension")
    require(all(len(labels[i][0]) == 3 for row in square_columns for i in row), "radical square path support")
    centroid = centroid_dimension(reference, d)
    require(centroid == 1, "scalar centroid by solving the full linear equations")
    require(tensor_ranks(algebra.sparse_tensor(), d) == [d, d, d], "all three flattenings have full rank")
    print(f"{name}: dimension {d}, radical dimensions {d - 7}/{square_dimension}/0, centroid {centroid}; "
          f"{d**2} products and {d**3} associative triples checked.")
    return algebra, reference


def change_basis(original, frame):
    n = len(original)
    inverse = frame.inv()
    return tuple(tuple(tuple(frame * sp.Matrix([
        sum(inverse[p, i] * inverse[q, j] * original[p][q][l] for p, q in product(range(n), repeat=2))
        for l in range(n)
    ])) for j in range(n)) for i in range(n))


def verify_tensor(source_table, target_table, comparison, dimension):
    columns = [[sparse(matrix[:, i]) for i in range(dimension)]
               for matrix in (comparison.left, comparison.right, comparison.output)]
    left, right, output = columns
    for i, j in product(range(dimension), repeat=2):
        desired = combine((a, c * v) for k, c in source_table.get((i, j), {}).items()
                          for a, v in output[k].items())
        computed = multiply(target_table, left[i], right[j])
        require(computed == desired, "tensor identity for independent site matrices")
    return dimension**2


def decorated_element(algebra, offset, radical_only=False):
    values = list(algebra.unit)
    if not radical_only:
        for i in range(7):
            values[i] = sp.Rational((-1)**i * (offset + i + 1), i + 1)
    indices = [algebra.arrows["0", "1"][0], algebra.arrows["1", "2"][-1],
               algebra.arrows["2", "b2"][0], algebra.paths["0", "2"][-1]]
    for i, index in enumerate(indices):
        values[index] = sp.Rational((-1)**i * (offset + i + 1), i + 2)
    return sp.ImmutableMatrix(values)


def lifting_choices(algebra, offset):
    return {
        "output_unit": decorated_element(algebra, offset),
        "right_unit": decorated_element(algebra, offset + 3),
        "conjugator": decorated_element(algebra, offset + 5, radical_only=True),
        "scales": (sp.Rational(-offset, 2), sp.Rational(offset + 1, 3)),
        "terminal_maps": (sp.ImmutableMatrix([[offset + 1]]), sp.ImmutableMatrix([[1, 2], [offset, 1]]),
                          sp.ImmutableMatrix([[-offset]]), sp.ImmutableMatrix([[2, offset], [1, -1]])),
    }


def check_units(algebra, table, choices):
    identity = sparse(algebra.unit)
    for key in ("output_unit", "right_unit", "conjugator"):
        unit = sparse(choices[key])
        inverse = sparse(algebra.unit_inverse(choices[key]))
        require(multiply(table, unit, inverse) == multiply(table, inverse, unit) == identity,
                "unit inverse checked from independent products in both orders")
    u, b = (sparse(choices[key]) for key in ("output_unit", "right_unit"))
    require(multiply(table, u, b) != multiply(table, b, u), "unit choices exercise noncommutative multiplication")


def compare_with_choices(source, target, source_table, target_table, frame, choices):
    check_units(target, target_table, choices)
    comparison = lift_comparison(source, target, frame, **choices)
    count = verify_tensor(source_table, target_table, comparison, source.dimension)
    recovered = extract_comparison(source, target, comparison)
    require(recovered.algebra.base_map == frame, "bilinear isomorphism extraction")
    for key in ("conjugator", "scales", "terminal_maps"):
        require(getattr(recovered.algebra, key) == choices[key], "all algebra lifting choices recovered")
    for key in ("output_unit", "right_unit"):
        require(getattr(recovered, key) == choices[key], "both tensor unit choices recovered")
    require(extract_isomorphism(source, target, recovered.algebra_map) == recovered.algebra,
            "direct algebra extraction agrees")
    return comparison, recovered, count


def check_nonassociative_composition():
    original = (((0, 1), (1, 0)), ((0, 0), (0, 1)))
    require(original[0][0] == (0, 1) and original[1][0] == (0, 0) and original[0][1] == (1, 0),
            "the two associations of the first basis vector in B differ")
    source, source_table = check_algebra(original, "Nonassociative input")
    frame1 = sp.ImmutableMatrix([[2, 1], [1, -1]])
    frame2 = sp.ImmutableMatrix([[1, 2], [0, -1]])
    middle_original = change_basis(original, frame1)
    target_original = change_basis(middle_original, frame2)
    middle = build_algebra(middle_original)
    target = build_algebra(target_original)
    middle_table, _ = travel_table(middle_original)
    target_table, _ = travel_table(target_original)
    first, first_witness, count1 = compare_with_choices(
        source, middle, source_table, middle_table, frame1, lifting_choices(middle, 2))
    sites = first.site_maps()
    require(exact(first.output.T * sites[2]) == sp.eye(source.dimension), "dual-site inverse transpose")
    require(TensorComparison.from_sites(*sites) == first, "reconstruct from three literal site maps")
    second, second_witness, count2 = compare_with_choices(
        middle, target, middle_table, target_table, frame2, lifting_choices(target, 3))
    composite = first.then(second)
    count3 = verify_tensor(source_table, target_table, composite, source.dimension)
    recovered = extract_comparison(source, target, composite)
    algebra1 = first_witness.algebra
    algebra2 = second_witness.algebra
    require(recovered.algebra.base_map == frame2 * frame1, "composition of recovered base maps")
    require(recovered.algebra_map == exact(second_witness.algebra_map * first_witness.algebra_map),
            "composition of recovered associative maps")
    require(recovered.algebra.scales == tuple(b * a for a, b in zip(algebra1.scales, algebra2.scales)),
            "composition of main-arrow scales")
    require(recovered.algebra.terminal_maps == tuple(b * a for a, b in zip(algebra1.terminal_maps, algebra2.terminal_maps)),
            "composition order for terminal matrices")
    require(recovered.algebra.conjugator == target.multiply(
        second_witness.algebra_map * algebra1.conjugator, algebra2.conjugator), "composition of vertex conjugators")
    for key in ("output_unit", "right_unit"):
        expected = target.multiply(getattr(second_witness, key), second_witness.algebra_map * getattr(first_witness, key))
        require(getattr(recovered, key) == expected, "composition order for tensor units")
    recovered_choices = {key: getattr(recovered, key) for key in ("output_unit", "right_unit")}
    recovered_choices.update({key: getattr(recovered.algebra, key) for key in ("conjugator", "scales", "terminal_maps")})
    require(lift_comparison(source, target, frame2 * frame1, **recovered_choices) == composite,
            "all matrices reconstructed from the composite parameters")
    require(lift_comparison(source, middle, frame1).then(lift_comparison(middle, target, frame2)) ==
            lift_comparison(source, target, frame2 * frame1), "the canonical section is functorial")
    identity = lift_comparison(source, source, sp.eye(source.n))
    require(identity.left == identity.right == identity.output == sp.eye(source.dimension), "section preserves identity")

    changed_left = first.left.as_mutable()
    changed_left[0, 0] += 1
    false_comparison = TensorComparison(changed_left, first.right, first.output)
    expect_rejected(lambda: extract_comparison(source, middle, false_comparison), "altered tensor left map rejected")
    changed_algebra = first_witness.algebra_map.as_mutable()
    changed_algebra[middle.paths["0", "2"][0], source.paths["0", "2"][0]] += 1
    expect_rejected(lambda: extract_isomorphism(source, middle, changed_algebra), "altered quotient product map rejected")
    nonunit = middle.unit.as_mutable()
    nonunit[0] = 0
    expect_rejected(lambda: lift_comparison(source, middle, frame1, right_unit=nonunit), "nonunit is rejected")
    expect_rejected(lambda: lift_isomorphism(source, middle, frame1, scales=(1, 0)), "zero scale is rejected")
    print(f"Composition with free choices: {count1 + count2 + count3} tensor identities; all parameters recovered.")
    print("Adversarial inputs rejected: altered tensor slot, altered path quotient, nonunit, and zero scale.")


def quadratic_product(value):
    return (((1, 0), (0, 1)), ((0, 1), (value, 0)))


def check_quadratic_obstruction():
    split_original = quadratic_product(1)
    nonsplit_original = quadratic_product(2)
    split = build_algebra(split_original)
    nonsplit = build_algebra(nonsplit_original)
    split_table, _ = travel_table(split_original)
    nonsplit_table, _ = travel_table(nonsplit_original)
    a, b = sp.symbols("a b")
    components = (a, b)
    square = [sp.expand(sum(components[i] * components[j] * nonsplit_original[i][j][l]
                            for i, j in product(range(2), repeat=2))) for l in range(2)]
    require(square[1] == 2 * a * b, "the nonzero second component forces a=0")
    obstruction = sp.Poly(square[0].subs(a, 0) - 1, b, domain=sp.QQ)
    require(obstruction.degree() == 2 and not obstruction.ground_roots(), "2 b^2 = 1 has no rational solution")
    expect_rejected(lambda: lift_comparison(split, nonsplit, sp.eye(2)), "naive rational comparison rejected")
    frame = sp.ImmutableMatrix([[1, 0], [0, sp.sqrt(2) / 2]])
    require(obstruction.as_expr().subs(b, frame[1, 1]) == 0, "quadratic extension supplies the missing coefficient")
    _, _, count = compare_with_choices(split, nonsplit, split_table, nonsplit_table, frame, lifting_choices(nonsplit, 4))
    print(f"Quadratic obstruction: no rational root of 2 b^2 - 1; {count} tensor identities verified over Q(sqrt(2)).")


def check_quaternion_obstruction():
    quaternion = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        quaternion[i][0][i] = quaternion[0][i][i] = 1
    for i in range(1, 4):
        quaternion[i][i][0] = -1
    for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        quaternion[i][j][k] = 1
        quaternion[j][i][k] = -1
    a, b, c, d = entries = sp.symbols("a b c d")
    conjugate = (a, -b, -c, -d)
    norm = [sp.expand(sum(entries[i] * conjugate[j] * quaternion[i][j][l]
                          for i, j in product(range(4), repeat=2))) for l in range(4)]
    require(norm == [a**2 + b**2 + c**2 + d**2, 0, 0, 0], "positive quaternion norm over Q")

    matrix_units = [sp.ImmutableMatrix(2, 2, lambda i, j: int(2 * i + j == k)) for k in range(4)]
    split_product = [[tuple(left * right) for right in matrix_units] for left in matrix_units]
    require(not any(split_product[0][3]), "split algebra has nonzero zero divisors")
    x = sp.diag(sp.I, -sp.I)
    y = sp.ImmutableMatrix([[0, 1], [-1, 0]])
    frame = sp.ImmutableMatrix.hstack(*(sp.ImmutableMatrix(list(m)) for m in (sp.eye(2), x, y, x * y)))
    source = build_algebra(quaternion)
    target = build_algebra(split_product)
    source_table, _ = travel_table(quaternion)
    target_table, _ = travel_table(split_product)
    comparison = lift_comparison(source, target, frame)
    count = verify_tensor(source_table, target_table, comparison, source.dimension)
    require(extract_comparison(source, target, comparison).algebra.base_map == frame,
            "quaternion splitting witness is recovered")
    print(f"Quaternion obstruction: positive rational norm versus zero divisors; {count} identities over Q(i).")


def main():
    zero, _ = check_algebra((), "Zero-dimensional input")
    zero_map = lift_comparison(zero, zero, sp.zeros(0))
    require(extract_comparison(zero, zero, zero_map).algebra.base_map == sp.zeros(0), "empty original basis")
    check_nonassociative_composition()
    check_quadratic_obstruction()
    check_quaternion_obstruction()
    print("All comparison construction regressions passed.")


if __name__ == "__main__":
    main()
