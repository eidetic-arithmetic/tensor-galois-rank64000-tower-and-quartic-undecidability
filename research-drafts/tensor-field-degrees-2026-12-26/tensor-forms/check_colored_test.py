"""Exact four-site colored cancellation regressions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

from colored_test import (
    Coordinate, ColoredTest, LocalInvariantTranslations, _quotient_character_images, first_field_failure,
)


TRIPLES = tuple(combinations(range(4), 3))
IDENTITY = frozenset({0})
FULL = frozenset({0, 1})


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def rejected(operation, description):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError(description)


def phase_tables(exponent, group_sizes, colored_lists):
    """Compute marks from literal colored lists for the trivial Galois group."""
    coordinates = []
    marks = {name: [] for name in colored_lists}
    translations = [[] for _ in range(exponent)]
    b = lcm(2, exponent)
    for i, (triple, size) in enumerate(zip(TRIPLES, group_sizes)):
        sign = (-1)**next(j for j in range(4) if j not in triple)
        for character in range(size):
            frequency = character * (exponent // size)
            coordinates.append(Coordinate(triple, IDENTITY, (frequency,)))
            for name, lists in colored_lists.items():
                marks[name].append(dict(Counter((b // size) * character * a % b for a in lists[i])))
            for shift, row in enumerate(translations):
                beta = sign * shift % exponent
                phase = (b // exponent) * frequency * (beta // (exponent // size))
                row.append(phase % b if beta % (exponent // size) == 0 else None)
    return ColoredTest(coordinates, marks, exponent, translations=translations)


def pairing(left, right):
    return sum(a * b for a, b in zip(left, right))


def verify_certificate(table, result):
    if result.passes:
        return
    mask = result.mask
    character = result.character
    require(len(mask) == len(character), "character length equals the mask length")
    require(all(pairing(character, row) % table.b == 0 for row in table.allowed_translations(mask)),
            "failure character annihilates every allowable translation")
    require(sorted(t for part in result.classes for t, _ in part) == sorted(result.survivors),
            "all and only survivors appear in the parts, with multiplicity")
    for part in result.classes:
        representative = part[0][0]
        total = table.field.zero
        for name, ratios in part:
            for i, phase in zip(mask, ratios):
                require(table.rows[name][i] == table.rows[representative][i] * table.roots[phase],
                        "the phase explanation is an exact arithmetic identity")
            total += table.roots[pairing(character, ratios) % table.b]
        require(total == table.field.zero, "all coefficients vanish for the displayed character")


def explicit_fourier(table, mask):
    """Small independent test by direct comparison and enumeration of characters."""
    survivors = [t for t in table.rows if all(table.rows[t][i] for i in mask)]
    buckets = []
    while survivors:
        t = survivors.pop(0)
        phases = []
        outside = []
        for u in [t, *survivors]:
            choices = [tuple(j for j, z in enumerate(table.roots) if table.rows[u][i] == table.rows[t][i] * z)
                       for i in mask]
            if all(choices):
                phases.append(tuple(c[0] for c in choices))
            else:
                outside.append(u)
        survivors = outside
        buckets.append(phases)
    optional = tuple(i for i, j in enumerate(mask) if not table.coordinates[j].trivial)
    for character in product(range(table.b), repeat=len(optional)):
        if any(pairing(character, tuple(row[i] for i in optional)) % table.b
               for row in table.allowed_translations(mask)):
            continue
        if not any(sum((table.roots[pairing(character, tuple(row[i] for i in optional)) % table.b]
                        for row in phases), table.field.zero) for phases in buckets):
            return False
    return True


def check_asymmetric_mask():
    data = {"left": ((0, 0, 1), (0, 0), (0,), (0,)),
            "right": ((0, 1, 1), (0, 1), (0,), (0,))}
    table = phase_tables(2, (2, 2, 1, 1), data)
    masks = tuple(table.admissible_masks())
    wanted = tuple(sorted(table.mandatory | {table.index[Coordinate(TRIPLES[0], IDENTITY, (1,))]}))
    failures = []
    for mask in masks:
        result = table.check_mask(mask)
        require(result.passes == explicit_fourier(table, mask), "direct Fourier replay on each asymmetric mask")
        if not result.passes:
            verify_certificate(table, result)
            failures.append(mask)
    require(len(masks) == 4 and failures == [wanted], "only the asymmetric partial mask fails")
    require(table.check_mask(tuple(range(len(table.coordinates)))).survivors == ("left",),
            "the missing phase is masked by a zero on the other triple")
    failed = table.check_mask(wanted)
    require(failed.survivors == ("left", "right") and len(failed.classes) == 1,
            "the surviving part consists of two vectors with opposite root phases")
    good = phase_tables(2, (2, 2, 1, 1), {"left": data["left"]})
    require(first_field_failure({"smaller table": good, "asymmetric table": table}) == ("asymmetric table", failed),
            "first failed intermediate field is reported with its mask")
    print("Asymmetric example: four admissible masks, only the partial mask on the first triple fails.")
    print("Both digits survive there with phases +1 and -1; the full mask leaves one digit and passes.")


def convolution(left, right, order):
    result = [Fraction(0)] * order
    for i, j in product(range(order), repeat=2):
        result[(i + j) % order] += left[i] * right[j]
    return tuple(result)


def check_root_phases():
    data = {f"phase {i}": ((i,), (0,), (0,), (0,)) for i in range(3)}
    table = phase_tables(3, (3, 3, 3, 3), data)
    first = {i for i, c in enumerate(table.coordinates) if c.triple == TRIPLES[0]}
    mask = tuple(sorted(table.mandatory | first))
    full = tuple(range(len(table.coordinates)))
    partial = table.check_mask(mask)
    failure = table.check_mask(full)
    require(partial.passes and partial.characters_tested == 1 and len(failure.classes) == 1,
            "allowed translations kill the visible phase only on the one-triple mask")
    require(not failure.passes and len(table.allowed_translations(full)) == 3, "the full-mask quotient retains a cubic phase")
    verify_certificate(table, failure)
    require(convolution((1, 1, 1), (Fraction(2, 3), Fraction(-1, 3), Fraction(-1, 3)), 3) == (0, 0, 0),
            "rational nonzero kernel vector for the cubic phase class")
    print("Cubic phases: 1+zeta_3+zeta_3^2 vanishes on the full quotient and is removed by partial-mask translations.")

    plus = (0, 0, 0, 0, 1, 2)
    minus = (1, 1, 1, 2, 2, 2)
    sign_case = phase_tables(3, (3, 1, 1, 1), {"plus": (plus, (0,), (0,), (0,)),
                                                     "minus": (minus, (0,), (0,), (0,))})
    bad = sign_case.check_mask(tuple(range(len(sign_case.coordinates))))
    require(sign_case.b == 6 and len(bad.classes) == 1 and not bad.passes, "an odd color exponent still needs -1")
    require(tuple(p for _, p in bad.classes[0])[1].count(3) == 2, "negative sign appears in both conjugate characters")
    verify_certificate(sign_case, bad)
    print("Odd color exponent 3 still needs b=6: two order-three color lists yield an obstructing ratio -1.")

    lists = {f"phase {i}": ((i, i, i), (0,), (0,), (0,)) for i in range(3)}
    lists["different magnitude"] = ((0, 0, 1), (0,), (0,), (0,))
    two_parts = phase_tables(3, (3, 1, 1, 1), lists)
    good = two_parts.check_mask(tuple(range(len(two_parts.coordinates))))
    require(good.passes and sorted(map(len, good.classes)) == [1, 3], "a separate phase class saves every character")
    require(good.passes == explicit_fourier(two_parts, good.mask), "two-part criterion matches direct calculation")
    print("A second magnitude class keeps the operator injective even when the cubic phase sum vanishes in its class.")


def check_admissibility():
    coordinates = []
    marks = []
    for i, triple in enumerate(TRIPLES):
        for subgroup in (IDENTITY, FULL):
            coordinates.append(Coordinate(triple, subgroup, (0,)))
            marks.append(2 if subgroup == IDENTITY or i else 0)
            if i == 0:
                coordinates.append(Coordinate(triple, subgroup, (1,)))
                marks.append(0)
    table = ColoredTest(coordinates, {"one regular child orbit": marks}, 2)
    active = table.index[Coordinate(TRIPLES[0], FULL, (1,))]
    closure = table.closures[active]
    require({table.index[Coordinate(TRIPLES[0], h, (0,))] for h in (IDENTITY, FULL)} <= closure,
            "higher nontrivial marks require both subgroup trivial marks")
    rejected(lambda: table.check_mask((*table.mandatory, active)), "a mask missing a required trivial mark")
    broken = table.check_mask(tuple(range(len(coordinates))))
    require(not broken.passes and not broken.survivors, "a regular orbit has no fixed points at the full subgroup")
    verify_certificate(table, broken)

    base = phase_tables(3, (3, 1, 1, 1), {"one": ((0,), (0,), (0,), (0,))})
    a = base.index[Coordinate(TRIPLES[0], IDENTITY, (1,))]
    rejected(lambda: base.check_mask((*base.mandatory, a)), "cyclotomic conjugate cannot be omitted")
    transported_coordinates = [Coordinate(t, IDENTITY, (0, 0)) for t in TRIPLES]
    transported_coordinates.extend(Coordinate(TRIPLES[0], IDENTITY, character)
                                   for character in ((1, 0), (0, 1), (1, 1)))
    marks = {"one": [2] * len(transported_coordinates)}
    i = transported_coordinates.index(Coordinate(TRIPLES[0], IDENTITY, (1, 0)))
    j = transported_coordinates.index(Coordinate(TRIPLES[0], IDENTITY, (0, 1)))
    transposition = list(range(len(transported_coordinates)))
    transposition[i], transposition[j] = j, i
    transported = ColoredTest(transported_coordinates, marks, 2, transports=(transposition,))
    rejected(lambda: transported.check_mask((*transported.mandatory, i)), "transported coordinates cannot be omitted")
    print("Admissibility checks subgroup restrictions, transported coordinates, conjugate characters and empty survivors.")


def check_phase_quotients():
    rng = Random(67310)
    count = 0
    for modulus, width in product((2, 3, 4, 6), range(1, 5)):
        for _ in range(7):
            translations = tuple(tuple(rng.randrange(modulus) for _ in range(width)) for _ in range(rng.randrange(4)))
            phases = tuple(tuple(rng.randrange(modulus) for _ in range(width)) for _ in range(4))
            expected = {tuple(pairing(x, p) % modulus for p in phases)
                        for x in product(range(modulus), repeat=width)
                        if all(pairing(x, d) % modulus == 0 for d in translations)}
            images = dict(_quotient_character_images(width, modulus, translations, phases))
            require(set(images) == expected, "compressed Smith test agrees with brute-force quotient characters")
            require(all(all(pairing(x, d) % modulus == 0 for d in translations) for x in images.values()),
                    "all retained representatives annihilate translations")
            count += 1
    print(f"Quotient characters: {count} Smith images agree with the full enumeration over prime and composite moduli.")


def phase_span(generators, width, modulus):
    group = {(0,) * width}
    for row in generators:
        group = {tuple((a + k * b) % modulus for a, b in zip(v, row))
                 for v, k in product(group, range(modulus))}
    return group


def tetrahedron_sign(tetrahedron, triple):
    return next(((-1)**i for i in range(4) if tetrahedron[:i] + tetrahedron[i + 1:] == triple), 0)


def check_split_invariants():
    sizes = []
    for sites, exponent in ((5, 3), (6, 2)):
        triples = tuple(combinations(range(sites), 3))
        coordinates = tuple(Coordinate(t, IDENTITY, (a,)) for t, a in product(triples, range(exponent)))
        alpha = (Fraction(1, exponent), Fraction(-1, exponent), 0)
        builder = LocalInvariantTranslations(1, ("finite", "finite", "real"),
                                             {IDENTITY: ((0, 1), (1, 1), (2, 1))},
                                             {(t, IDENTITY): (alpha,) for t in triples})
        table = ColoredTest(coordinates, {"all zero colors": [1] * len(coordinates)}, exponent,
                            invariant_translations=builder)
        mask = tuple(range(len(coordinates)))
        actual = phase_span(table.allowed_translations(mask), len(mask), table.b)
        # Contract to site zero. The boundaries of the corresponding tetrahedra are a basis.
        expected_generators = [tuple(table.b // exponent * tetrahedron_sign((0, *tail), c.triple)
                                     * c.character[0] % table.b for c in coordinates)
                               for tail in combinations(range(1, sites), 3)]
        expected = phase_span(expected_generators, len(mask), table.b)
        require(actual == expected and len(actual) == exponent**len(expected_generators),
                "the split arithmetic phases are exactly the tetrahedron boundary cycles")
        require(table.check_mask(mask).passes, "the larger-site full mask works for a single positive digit")
        sizes.append((sites, len(triples), len(actual)))
    print(f"Split Brauer profiles: (sites, triples, phase subgroup order) = {sizes}.")


def check_quadratic_invariants():
    # Q(sqrt(2)) is nonsplit at 2, 3, and 5, and split at 7 and infinity.
    downstairs = ((0, 1), (1, 1), (2, 1), (3, 1), (4, 1))
    upstairs = ((0, 2), (1, 2), (2, 2), (3, 1), (3, 1), (4, 1), (4, 1))
    alpha = (0, Fraction(1, 2), Fraction(1, 2), 0, 0, 0, 0)
    coordinates = tuple(c for t in TRIPLES for c in (
        Coordinate(t, IDENTITY, (0,)), Coordinate(t, IDENTITY, (1,)), Coordinate(t, FULL, ()),
    ))
    builder = LocalInvariantTranslations(2, ("finite",) * 4 + ("real",),
                                         {IDENTITY: upstairs, FULL: downstairs},
                                         {(t, IDENTITY): (alpha,) for t in TRIPLES})
    # Each child consists of a regular two-letter orbit with color alpha and one fixed zero color.
    table = ColoredTest(coordinates, {"one digit": [3, -1, 1] * 4}, 2, invariant_translations=builder)
    over_l = tuple(i for i, c in enumerate(coordinates) if c.subgroup == IDENTITY)
    over_k = tuple(sorted((*over_l, table.index[Coordinate(TRIPLES[0], FULL, ())])))
    for mask in (over_l, over_k):
        actual = phase_span(table.allowed_translations(mask), len(mask), table.b)
        expected = set()
        # Work in quarter-invariants and independently use the sole tetrahedron boundary.
        for beta in product(range(4), repeat=5):
            if sum(beta) % 4 or beta[-1] % 2:
                continue
            phases = []
            for i in mask:
                c = coordinates[i]
                sign = tetrahedron_sign(tuple(range(4)), c.triple)
                restriction = tuple(sign * beta[v] * degree % 4
                                    for v, degree in (upstairs if c.subgroup == IDENTITY else downstairs))
                if c.subgroup == IDENTITY and restriction == tuple(int(4*x) for x in alpha):
                    phases.append(c.character[0])
                elif any(restriction):
                    break
                else:
                    phases.append(0)
            else:
                expected.add(tuple(phases))
        require(actual == expected and len(actual) == (2 if mask == over_l else 1),
                "quarter-invariant enumeration agrees with the masked kernel")
    # The nonzero phase needs quarter-invariants: at either inert place, doubling a half-invariant is zero.
    require(2 * Fraction(1, 4) == Fraction(1, 2), "the full splitting-field precision is necessary")
    invalid = list(coordinates)
    invalid[1] = Coordinate(TRIPLES[0], IDENTITY, (1, 0))
    rejected(lambda: ColoredTest(invalid, {}, 2, invariant_translations=builder),
             "character vectors use the actual supplied generators")
    print("Quadratic Brauer profile: quarter-invariant replay gives two phases over L and one after the E-mask restriction.")


def main():
    check_asymmetric_mask()
    check_root_phases()
    check_admissibility()
    check_phase_quotients()
    check_split_invariants()
    check_quadratic_invariants()
    print("All colored cancellation regressions passed.")


if __name__ == "__main__":
    main()
