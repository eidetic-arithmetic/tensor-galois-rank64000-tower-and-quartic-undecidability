"""Independent tagged construction for G=C4, q=m=4, one input, two tags.

The ambient group has 1,048,576 elements. Compute its coset marks by
counting normalizers, then check them independently by counting conjugating
elements coordinate by coordinate. Never materialize the ambient group.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, lcm


Q = 4
BASE = 4
MODULUS = lcm(Q, BASE)
COORDINATES = 3
ORDERS = (1, 2, 4)
POINTS = tuple(product(range(2), range(Q)))
VECTORS = tuple(
    ((-sum(rest)) % MODULUS,) + rest
    for rest in product(range(MODULUS), repeat=BASE - 1)
)
AMBIENT_ORDER = BASE * len(VECTORS) ** COORDINATES
GRAPHS = tuple(
    (d, z) for d in reversed(ORDERS)
    for z in product(range(d), repeat=COORDINATES)
)


def tag(i, n):
    return n, int(i == 0), int(i == 1)


def graph(d, z):
    return d, tuple(x % d for x in z)


def cocycle(a, g):
    return tuple(a * (int(j == g) - int(j == 0)) % MODULUS for j in range(BASE))


def shift(g, v):
    return tuple(v[(j - g) % BASE] for j in range(BASE))


@cache
def normalizer(d):
    invariants = MODULUS ** (BASE // d - 1) * d
    assert invariants == sum(v == shift(BASE // d, v) for v in VECTORS)
    return BASE * invariants ** COORDINATES


def mark(form, orbit):
    d, z = form
    e, w = orbit
    if e % d or graph(d, w) != (d, z):
        return 0
    return normalizer(d) // e


@cache
def conjugator_count(g, d, a, b):
    """Solve (v,g) (b c(h),h) (v,g)^-1 = (a c(h),h)."""
    h = BASE // d % BASE
    source = shift(g, cocycle(b, h))
    target = cocycle(a, h)
    return sum(
        tuple((x + y - z) % MODULUS for x, y, z in zip(source, v, shift(h, v))) == target
        for v in VECTORS
    )


def mark_by_cosets(form, orbit):
    """Count fixed cosets (v,g)K_w, testing a generator of H_z."""
    d, z = form
    e, w = orbit
    if e % d:
        return 0
    count = 0
    for g in range(BASE):
        product_count = 1
        for a, b in zip(z, w):
            product_count *= conjugator_count(g, d, a, b)
        count += product_count
    assert count % e == 0
    return count // e


def check_graphs():
    for d in ORDERS:
        h = BASE // d % BASE
        norm_zero = {
            v for v in VECTORS
            if all(sum(shift(i * h, v)[j] for i in range(d)) % MODULUS == 0
                   for j in range(BASE))
        }
        coboundaries = {
            tuple((a - b) % MODULUS for a, b in zip(v, shift(h, v)))
            for v in VECTORS
        }
        classes = [{
            tuple((a + b) % MODULUS for a, b in zip(cocycle(n, h), u))
            for u in coboundaries
        } for n in range(d)]
        assert len(set().union(*classes)) == len(norm_zero) == sum(map(len, classes))
        assert set().union(*classes) == norm_zero
        for a, b in product(range(MODULUS), repeat=2):
            conjugate = all(conjugator_count(g, d, a, b) > 0 for g in range(BASE))
            assert conjugate == ((a - b) % d == 0)
    for a, b in product(GRAPHS, repeat=2):
        assert mark(a, b) == mark_by_cosets(a, b)

    # The module is characteristic. An abelian subgroup meeting a
    # nontrivial projection is bounded by 4 times the size of a fixed module.
    assert all(normalizer(d) < len(VECTORS) ** COORDINATES for d in (2, 4))
    # All subgroups meeting the module trivially are graph subgroups, since
    # the coordinate cocycle enumeration above exhausts each H^1(H,I).
    # The sum on these graph classes is therefore automorphism invariant.
    print(f"{len(GRAPHS)} graph classes in order {AMBIENT_ORDER}; "
          f"all {len(GRAPHS) ** 2} coset marks checked")


def total_mark(orbits, form):
    return sum(count * mark_by_cosets(form, orbit) for orbit, count in orbits.items())


def prescribe(code):
    marks = {orbit: 0 for orbit in GRAPHS}
    active = {}
    for d in ORDERS:
        period = gcd(Q, d)
        active[d] = d > 1 and all(
            code[i, n] == code[i, n % period] for i, n in POINTS
        )
        if active[d]:
            for (i, n), value in code.items():
                form = graph(d, tag(i, n))
                assert marks[form] in (0, value)
                marks[form] = value
    return marks, active


def invert(target):
    rational = {}
    for form in GRAPHS:
        remainder = target[form] - sum(
            count * mark(form, orbit) for orbit, count in rational.items()
        )
        rational[form] = Fraction(remainder, mark(form, form))
    scale = lcm(*(x.denominator for x in rational.values()))
    result = {orbit: int(x * scale) for orbit, x in rational.items()}
    assert all(total_mark(result, h) == scale * value for h, value in target.items())
    return result, scale


def compile_component(code):
    marks, active = prescribe(code)
    virtual, scale = invert(marks)
    blanket = max(1, -min(virtual.values()))
    ordinary = {orbit: blanket + count for orbit, count in virtual.items()}
    cover = max(ordinary.values()) + 1
    invariant = {orbit: cover for orbit in GRAPHS}
    complement = {orbit: cover - count for orbit, count in ordinary.items()}
    assert all(x >= 0 for x in ordinary.values())
    assert all(x > 0 for x in complement.values())
    return virtual, scale, ordinary, invariant, complement, active


def orbit_types(orbits, d, z, *, signed=False):
    """Recover multiplicities of actual H-orbits by fixed-coset counts."""
    counts = {}
    for length in (e for e in ORDERS if d % e == 0):
        fixed = total_mark(orbits, graph(d // length, z))
        remainder = fixed - sum(k * v for k, v in counts.items() if length % k == 0)
        assert remainder % length == 0
        counts[length] = remainder // length
        assert signed or counts[length] >= 0
    return Counter({k: v for k, v in counts.items() if v})


def times(first, second):
    result = Counter()
    for a, b in product(first, second):
        result[lcm(a, b)] += first[a] * second[b] * gcd(a, b)
    return result


def difference(first, second):
    result = Counter(first)
    result.subtract(second)
    return result


def equal(first, second):
    return all(x == 0 for x in difference(first, second).values())


def gates(d, extension_degree):
    """Signed [degree points] - [field], using a subfield of Q(zeta_5)."""
    # The field of degree s is a regular C_s-set inflated to the C4.
    cycle_length = d // gcd(d, BASE // extension_degree)
    return Counter({1: extension_degree}), Counter({cycle_length: extension_degree // cycle_length})


def check_component(name, code, extension_degree):
    virtual, scale, ordinary, invariant, complement, active = compile_component(code)
    output = {}
    top_marks = {}
    surviving = []
    for d in ORDERS:
        plus, minus = gates(d, extension_degree)
        separates = active[d] and not equal(plus, minus)
        if separates:
            surviving.append(d)

        x = {p: orbit_types(ordinary, d, tag(*p)) for p in POINTS}
        y = {p: orbit_types(complement, d, tag(*p)) for p in POINTS}
        full = {p: orbit_types(invariant, d, tag(*p)) for p in POINTS}
        observed = {p: times(x[p], plus) + times(y[p], minus) for p in POINTS}
        output[d] = observed
        top_marks[d] = tuple(observed[p][1] for p in POINTS)
        for p in POINTS:
            assert full[p] == full[POINTS[0]]
            assert x[p] + y[p] == full[p]
            for proper in (j for j in ORDERS if d % j == 0 and j < d):
                value = total_mark(virtual, graph(proper, tag(*p)))
                assert value == (scale * code[p] if active[proper] else 0)
            assert all(
                x[p] == orbit_types(ordinary, d, tag(p[0], p[1] + Q * lift))
                for lift in (-1, 1)
            )
        for p, q in product(POINTS, repeat=2):
            signed = times(difference(x[p], x[q]), difference(plus, minus))
            assert equal(difference(observed[p], observed[q]), signed)
            assert (observed[p] == observed[q]) == (not separates or code[p] == code[q])
            if separates and code[p] != code[q]:
                assert observed[p][1] != observed[q][1]

    print(f"{name}: scale={scale}, compatible orders={[d for d in ORDERS if active[d]]}, "
          f"surviving orders={surviving}")
    print(f"  gated fixed points by order {top_marks}")
    return output


def compare_separate_labels(partitions):
    """Cross-check equality relations using the older, separate-label code."""
    from disconnected_codes import DisconnectedCodes, cyclic

    separate = DisconnectedCodes(cyclic(BASE), Q, 1)
    for code, tagged_family in partitions:
        supplied = {i: {(n,): code[i, n] for n in range(Q)} for i in range(2)}
        sets = separate.build(supplied)
        for h in separate.base.subgroups:
            signatures = {
                (i, n): separate.restriction(sets.ordinary[i], h, (n,))
                for i, n in POINTS
            }
            tagged = tagged_family[len(h)]
            for p, q in product(POINTS, repeat=2):
                assert (signatures[p] == signatures[q]) == (tagged[p] == tagged[q])
    print("tagged and separate-label constructions agree on both partition comparisons")


def check_decorated_gate():
    """Test the disjunction with a real norm torsor and a field embedding."""
    # Put F = Q(sqrt(5)) and L = Q(zeta_5). The alternatives are an
    # embedding of F with the torsor N_{F(i)/F}(x) = -1 neutral, or an
    # embedding of L with trivial decoration. For the six fields below,
    # the first torsor is neutral exactly when the field contains i:
    # the fields without i are totally real and this norm is positive.
    results = []
    for d, imaginary in product(reversed(ORDERS), (False, True)):
        success = (d <= 2 and imaginary) or d == 1
        neutral_points = 0
        local_nonzero = False
        for j in ORDERS:
            # Factors of E tensor L^{H_j} all have projection H_intersection.
            intersection = gcd(d, j)
            factors = BASE * intersection // (d * j)
            if intersection < j:
                continue  # the top-only signed H_j-set restricts to zero
            # The decorated product over the underlying factor W is
            # zero if any neutral-minus-torsor term vanishes.
            quadratic_embeddings = 2 if j <= 2 else 0
            quartic_embeddings = 4 if j == 1 else 0
            neutral_alternative = (quadratic_embeddings and imaginary) or quartic_embeddings
            if neutral_alternative:
                continue
            local_nonzero = True
            if intersection == d:
                top_mark = 1 if j == 1 else 2
                neutral_points += factors * top_mark
        assert local_nonzero == (not success)
        assert (neutral_points > 0) == (not success)
        results.append(neutral_points)
    assert results == [2, 2, 4, 0, 0, 0]
    print("decorated disjunction at Q, Q(i), F, F(i), L, L(i): signed neutral counts",
          results)


def main():
    check_graphs()
    fine = {(i, n): (i + n) % 4 + 1 for i, n in POINTS}
    coarse = {(i, n): (i + n) % 2 + 1 for i, n in POINTS}
    # For E equal to Q, Q(sqrt(5)), or Q(zeta_5), the image H has order
    # 4, 2, or 1 respectively. These field gates detect embeddings of the
    # quartic and quadratic fields, respectively.
    fine_family = check_component("fine partition", fine, extension_degree=2)
    coarse_family = check_component("coarse partition", coarse, extension_degree=4)
    labels = {(i, n): 1 + i for i, n in POINTS}
    check_component("label partition suppressed by its gate", labels, extension_degree=1)
    for d in ORDERS:
        expected = {1: {p: 0 for p in POINTS}, 2: coarse, 4: fine}[d]
        for p, q in product(POINTS, repeat=2):
            actual = (fine_family[d][p], coarse_family[d][p]) == (
                fine_family[d][q], coarse_family[d][q]
            )
            assert actual == (expected[p] == expected[q])
        assert len({(tuple(sorted(fine_family[d][p].items())),
                     tuple(sorted(coarse_family[d][p].items()))) for p in POINTS}) == d
    print("every compared pair: 4 classes over Q, 2 over Q(sqrt(5)), 1 over Q(zeta_5)")
    compare_separate_labels(((fine, fine_family), (coarse, coarse_family)))
    check_decorated_gate()


if __name__ == "__main__":
    main()
