"""Exact checks for the modular profile test and the arithmetic forcing bounds."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random

import sympy as sp

from index_profiles import (
    NumericalMonoid,
    PlaceProfile,
    TargetList,
    cofactor_crt,
    cofactor_generators,
    cofactor_plan,
    compress_weights,
    index_modulus,
    lift_profile_at_prime,
    partition_upper,
    permitted_weight,
    power_bounds,
    solve_congruences,
    solve_index_profiles,
    universal_bounds,
    valuation,
)


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def rejected(operation, description):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError(description)


@lru_cache(maxsize=None)
def partitions(n, smallest=1):
    if n == 0:
        return ((),)
    return tuple((first, *tail) for first in range(smallest, n + 1)
                 for tail in partitions(n - first, first))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def check_smith():
    rng = Random(62140)
    count = 0
    for modulus, shape in product(range(2, 9), ((1, 3), (2, 2), (2, 3), (3, 2))):
        u, v = shape
        for _ in range(12):
            matrix = [[rng.randint(-6, 6) for _ in range(v)] for _ in range(u)]
            rhs = [rng.randrange(modulus) for _ in range(u)]
            slow = next((x for x in product(range(modulus), repeat=v)
                         if all((dot(row, x) - c) % modulus == 0 for row, c in zip(matrix, rhs))), None)
            fast = solve_congruences(matrix, rhs, modulus)
            require((slow is None) == (fast is None), "Smith solvability agrees with brute force")
            if fast is not None:
                require(all((dot(row, fast) - c) % modulus == 0 for row, c in zip(matrix, rhs)), "Smith witness")
            count += 1
    print(f"Smith congruences: {count} systems matched brute force over prime and composite moduli.")


def slow_place(place, targets, coefficients, modulus):
    rows = tuple((i, w) for i, factors in enumerate(place.generator_factors) for w in factors)
    rows += tuple((len(place.generator_factors), w) for w in place.auxiliary_weights)
    for target in targets:
        possible = {(0,) * len(target.degrees)}
        for (i, w), factors in zip(rows, target.divisibilities):
            rows_allowed = {tuple(w * x % modulus for x in values)
                            for values in product(*(range(0, modulus, gcd(r, modulus)) for r in factors))
                            if sum(values) % modulus == coefficients[i]}
            possible = {tuple((a + b) % modulus for a, b in zip(row, old))
                        for row, old in product(rows_allowed, possible)}
        if tuple(d % modulus for d in target.degrees) in possible:
            return True
    return False


def slow_profile(degrees, index, n, places, modulus):
    candidates = [tuple(c for c in place.candidates if sum(c.degrees) == n) for place in places]
    for t in product(range(modulus), repeat=len(degrees)):
        aux = (n // index - dot(tuple(d // index for d in degrees), t)) % modulus
        if all(slow_place(place, targets, (*t, aux), modulus) for place, targets in zip(places, candidates)):
            return True
    return False


def verify_profile(solution, degrees, index, n, places, modulus):
    if solution is None:
        return
    t = (*solution.coefficients, solution.auxiliary_coefficient)
    require((dot(tuple(d // index for d in degrees) + (1,), t) - n // index) % modulus == 0,
            "the auxiliary coefficient is tied to the shared original coefficients")
    for place, target, entries in zip(places, solution.targets, solution.entries):
        require(target in place.candidates, "target list was supplied at the same place")
        rows = tuple((i, w) for i, factors in enumerate(place.generator_factors) for w in factors)
        rows += tuple((len(degrees), w) for w in place.auxiliary_weights)
        for (i, _), entries_row, factors in zip(rows, entries, target.divisibilities):
            require(sum(entries_row) % modulus == t[i], "a row uses the shared coefficient")
            require(all(x % gcd(r, modulus) == 0 for x, r in zip(entries_row, factors)), "row divisibilities")
        for a, w in enumerate(target.degrees):
            require(sum(value * entries[j][a] for j, (_, value) in enumerate(rows)) % modulus == w % modulus,
                    "target column weights are attained")


def unramified_target(partition, degrees, aux, name=""):
    rows = tuple(h for factors in degrees for h in factors) + aux
    return TargetList(partition, tuple(tuple(w // gcd(h, w) for w in partition) for h in rows), name)


def check_profile_system():
    degrees = (2, 4)
    modulus = index_modulus(2, 2)
    require(modulus == 4 and index_modulus(12, 96) == 2**8 * 3**5, "modulus uses integer prime logarithms")
    factors_a, aux_a = ((1, 1), (4,)), (2,)
    factors_b, aux_b = ((2,), (4,)), (1, 1)
    first = PlaceProfile(factors_a, aux_a, (unramified_target((2,), factors_a, aux_a),))
    second = PlaceProfile(factors_b, aux_b, (unramified_target((2,), factors_b, aux_b),))
    one = solve_index_profiles(degrees, 2, 2, (first,))
    two = solve_index_profiles(degrees, 2, 2, (second,))
    require(one.coefficients[0] % 2 == 0 and two.coefficients[0] % 2 == 1, "the two places require opposite t1 parity")
    require(solve_index_profiles(degrees, 2, 2, (first, second)) is None, "allowing per-place t1 gives a false positive")
    alternative = unramified_target((1, 1), factors_b, aux_b, "split alternative")
    expanded_second = PlaceProfile(factors_b, aux_b, (*second.candidates, alternative))
    good = solve_index_profiles(degrees, 2, 2, (first, expanded_second))
    require(good is not None and good.targets[1] == alternative, "candidate lists are tested with common coefficients")
    verify_profile(good, degrees, 2, 2, (first, expanded_second), modulus)
    actual_fields = ((10,), (5, 5))
    lifted_t, lifted_rows = lift_profile_at_prime(degrees, 2, 2, (first, expanded_second), good,
                                                  actual_fields, 2, modulus)
    for place, target, factors, entries in zip((first, expanded_second), good.targets, actual_fields, lifted_rows):
        weights = tuple(h for family in place.generator_factors for h in family) + factors
        for a, degree in enumerate(target.degrees):
            require(sum(row[a] * h for h, row in zip(weights, entries)) == degree,
                    "modular lift balances the exact auxiliary field weights")
    require(dot((*degrees, 10), lifted_t) == 2 and lifted_t[-1].denominator % 2,
            "lift gives the exact common coefficient at the auxiliary degree ten")
    wrong_direction = PlaceProfile(((2,),), (2,), (TargetList((4,), ((1,), (2,))),))
    rejected(lambda: solve_index_profiles((2,), 2, 4, (wrong_direction,)), "r(W,V) substituted for r(V,W)")

    rng = Random(92705)
    hits = 0
    for trial in range(72):
        n = rng.choice((2, 4))
        input_degrees = rng.choice(((2,), (4,), (2, 4), (4, 6)))
        places = []
        for _ in range(rng.randint(1, 3)):
            factors = tuple(rng.choice(partitions(d)) for d in input_degrees)
            aux = rng.choice(partitions(2))
            small_targets = tuple(part for part in partitions(n) if len(part) <= 2)
            chosen = [(n,)] if trial % 3 == 0 else rng.sample(small_targets, 2)
            targets = tuple(unramified_target(part, factors, aux) for part in chosen)
            places.append(PlaceProfile(factors, aux, targets))
        modulus = index_modulus(2, n)
        fast = solve_index_profiles(input_degrees, 2, n, places)
        require((fast is not None) == slow_profile(input_degrees, 2, n, places, modulus), "slow fixed-profile search")
        verify_profile(fast, input_degrees, 2, n, places, modulus)
        hits += fast is not None
    require(0 < hits < 72, "random cases contain both feasible and infeasible profiles")
    print(f"Modular profiles: {hits}/72 pass the independent search; two individually passing places can conflict.")
    print("A split target repairs the conflict and lifts at 2 with auxiliary degree 10; reversed relative GCDs are rejected.")


def check_compression():
    rng = Random(22611)
    tests = 0
    for modulus in (4, 8, 9, 12, 72, 200):
        for _ in range(35):
            weights = tuple(rng.randrange(modulus) for _ in range(rng.randrange(1, 9)))
            compressed = compress_weights(weights, modulus)
            require(0 < len(compressed) <= 3, "compression keeps a nonempty class")
            require(sum(compressed) % modulus == sum(weights) % modulus, "compression preserves total weight")
            require(gcd(modulus, *weights) == gcd(modulus, *compressed), "compression preserves generated ideal")
            for prime in sp.factorint(modulus):
                minimum = min(valuation(w, prime, valuation(modulus, prime)) for w in weights)
                require(all(valuation(w, prime, valuation(modulus, prime)) == minimum for w in compressed),
                        "all compressed weights preserve permitted valuation bounds")
            tests += 1
    require(permitted_weight(2, 2, 8, 3, {2: 3}) and not permitted_weight(4, 2, 8, 3, {2: 3}),
            "all tame quadratic fields represented force equality of valuations")
    require(permitted_weight(4, 2, 8, 2, {2: 3}) and not permitted_weight(1, 2, 8, 2, {2: 3}),
            "the wild prime has only the lower valuation bound")
    require(permitted_weight(0, 8, 8, 3, {2: 3}), "valuation cap permits zero residue")
    print(f"Auxiliary weights: {tests} CRT compressions preserve total, ideal and the permitted valuations.")


def check_monoids_and_actions():
    lower, upper = universal_bounds((12, 20), 2)
    require(lower.gcd == upper.gcd == 4 and lower.generators == (12, 20, 64), "universal sandwich gcd")
    require(power_bounds(12, 2) == (6, 6), "twelve forces 64 and no smaller two-power")
    require(partition_upper((12,), 2).generators == (12, 64), "whole intersection for twelve")
    for index in (2, 4):
        lower, upper = universal_bounds((12,), index)
        require(lower.generators == (12, 64) and upper.generators == (4,), "index two and four have the same lower generators")

    exponents = 0
    for p, a, m in product((2, 3, 5), (1, 2, 3), range(1, 29)):
        if m % p == 0:
            continue
        d = p**a * m
        certified = NumericalMonoid([d, *cofactor_generators(d, p).values()])
        minimum, maximum = power_bounds(d, p)
        require(a <= minimum <= maximum <= a * m, "universal power bracket")
        for e in range(a, a * m + 1):
            representation = cofactor_crt(d, p, e)
            require((representation is not None) == (p**e in certified), "CRT agrees with independent Apéry membership")
            if representation is not None:
                require(sum(x * c for x, c in representation.items()) == p**e, "exact CRT representation")
            exponents += 1
        require(cofactor_crt(d, p, a * m) is not None, "the general cofactor bound is attained by CRT")
    require(2**15 == 2 * 10**3 + 3 * 6**5 + 248 * 30, "exceptional small D=2 cofactor identity")
    for p, m in product((2, 3, 5, 7), repeat=2):
        if p != m:
            require(partition_upper((p * m,), p).generators == tuple(sorted((p * m, p**m))),
                    "two distinct prime sharp monoid")
            require(power_bounds(p * m, p) == (m, m), "the sharp exponent is the prime cofactor")
    print(f"Universal monoids: {exponents} prime-power CRT memberships checked; degree 12 gives <12,64>.")

    actions = 0
    for p, m in ((2, 3), (3, 2), (5, 2)):
        actions += translation_subgroups(p, m)
    print(f"Independent local translations: {actions} literal subgroups checked for the prime-to-p orbit test.")


def translation_subgroups(p, m):
    elements = tuple((v, s) for v in product(range(p), repeat=m) for s in range(m))
    indices = {element: i for i, element in enumerate(elements)}

    def multiply(left, right):
        v, s = elements[left]
        w, t = elements[right]
        return indices[tuple((v[i] + w[(i - s) % m]) % p for i in range(m)), (s + t) % m]

    table = [[multiply(i, j) for j in range(len(elements))] for i in range(len(elements))]

    def closure(generators):
        seen = {0}
        frontier = [0]
        for a in frontier:
            for b in generators:
                c = table[a][b]
                if c not in seen:
                    seen.add(c)
                    frontier.append(c)
        return frozenset(seen)

    groups = {frozenset({0}): ()}
    queue = [frozenset({0})]
    for group in queue:
        for i in set(range(1, len(elements))) - group:
            added = (*groups[group], i)
            enlarged = closure(added)
            if enlarged not in groups:
                groups[enlarged] = added
                queue.append(enlarged)
        index = len(elements) // len(group)
        has_prime_to_p = False
        for b, x in product(range(m), range(p)):
            orbit = {((b + s) % m, (x + v[(b + s) % m]) % p) for v, s in map(elements.__getitem__, group)}
            has_prime_to_p |= len(orbit) % p != 0
        if has_prime_to_p:
            require(any(index % d == 0 for d in partition_upper((p * m,), p).generators),
                    "subgroup with a prime-to-p orbit satisfies a divisibility branch")
    return len(groups)


def check_cofactor_plans():
    count = 0
    cases = set()
    for d, p in ((6, 2), (10, 2), (12, 2), (12, 3), (14, 2), (18, 2), (20, 2), (22, 2), (24, 2), (30, 2)):
        for q in cofactor_generators(d, p):
            for local in partitions(d):
                plan = cofactor_plan(d, p, q, local)
                require(plan.target == (d // q)**q, "cofactor target")
                require(plan.subset_rows + dot(local, plan.identity_repeats) == plan.target, "exact number of rows")
                if plan.subset_orbit is not None:
                    require(plan.subset_rows == plan.subset_repeats * (local[plan.subset_orbit] // plan.modulus_part)**plan.modulus_part,
                            "subset-incidence family has the stated number of rows")
                if plan.correction_orbit is not None:
                    j = plan.correction_orbit
                    require(plan.identity_repeats[j] > 0 and dot(local, plan.corrections) == 0,
                            "one identity copy is available and every corrected row still sums to one")
                    columns = list(map(Fraction, plan.identity_repeats))
                    if plan.subset_orbit is not None:
                        i = plan.subset_orbit
                        columns[i] += Fraction(plan.subset_rows, local[i])
                    for before, change in zip(columns, plan.corrections):
                        require(change.denominator % p and before + local[j] * change == Fraction(plan.target, d),
                                "all corrections are p-integral and attain the common column sum")
                    common = gcd(*local)
                    x = [h // common for h in local]
                    require(plan.residual >= min(x) * max(x), "numerical margin estimate")
                    cases.add("r=1" if plan.modulus_part == 1 else "r=q" if plan.modulus_part == q else "1<r<q")
                count += 1
    require(len(cases) == 3, "all three cases of the numerical cofactor bound are exercised")
    print(f"Cofactor matrices: {count} partitions checked, with exact row sums and prime-integral column corrections.")


def check_110():
    prime = 2
    target = 2**16
    lower_obstruction = partition_upper((66, 44), prime)
    require(lower_obstruction.generators == (44, 66, 88, 3 * 2**11, 2**22, 2**33), "six generators for 66+44")
    require(2**15 not in lower_obstruction and 2**16 in lower_obstruction, "66+44 excludes exponent 15 and admits 16")
    residue = (16 * pow(3, -1, 11)) % 11
    require(residue == 9 and residue * 3 * 2**11 > 2**15, "modulo eleven obstruction")
    require(power_bounds(110, prime, ((66, 44),))[0] == 16, "generic lower power bound detects the chosen partition")
    require(5 * 2**11 + 64 * 11 * 2**5 == 2**15, "ordinary transitive row count")
    require(5 * 2**11 + 4 * 11**2 * 2**5 + 64 * 110 == 2**15, "exceptional transitive row count")
    for q in range(1, 11):
        geometric = sum(q**j for j in range(5)) % 11
        require((geometric == 0) == (q != 1 and pow(q, 5, 11) == 1), "exceptional order-five descent condition")

    def first_correction(h, w, n):
        t = Fraction(n, 110)
        factor = t / w
        scale = 1 - (110 - h) * factor
        require(n % w == 0 and factor.denominator % 2 and scale.denominator % 2, "first correction integral margins")
        require(scale + (110 - h) * factor == 1, "rows still have sum one")
        require((n // w - 1 + scale) * Fraction(w, h) == t and w * factor == t, "first correction columns")

    def second_correction(local, width=0, copies=0, chosen=0):
        common = gcd(*local)
        z = tuple(h // common for h in local)
        residual, remainder = divmod(target - copies * width, 2 * common)
        require(not remainder and residual >= min(z) * max(z), "110 residual estimate")
        j = next(i for i, h in enumerate(z) if h % 2)
        combination = NumericalMonoid(z).representation(residual - z[j])
        require(combination is not None, "reserve one odd normalized input orbit")
        identities = [0] * len(local)
        identities[j] = 2
        for size, count in combination.items():
            identities[z.index(size)] += 2 * count
        require(dot(identities, local) + copies * width == target, "110 row total")
        columns = list(map(Fraction, identities))
        columns[chosen] += Fraction(copies * width, local[chosen])
        require(all((value / 2).denominator % 2 for value in columns), "initial column sums are even")
        t = Fraction(target, 110)
        corrections = [(t - c) / local[j] for c in columns]
        require(all(x.denominator % 2 for x in corrections) and dot(local, corrections) == 0,
                "second correction is dyadic integral and preserves row sums")
        require(all(c + local[j] * x == t for c, x in zip(columns, corrections)), "110 target column sums")

    for n in (2**15, 2**16):
        for odd in range(1, 110, 2):
            first_correction(odd, 1, n)
            if 2 * odd <= 110:
                first_correction(2 * odd, 2, n)
    second_correction((66, 44), 3 * 2**11, 7)
    second_correction((2, 2, 2, 104))
    compressed = 0
    for total, common in ((11, 10), (5, 22)):
        for normalized in partitions(total):
            if len(normalized) < 2 or gcd(*normalized) != 1:
                continue
            local = tuple(common * h for h in normalized)
            eligible = {1, 2, 3, 4, 6, 7, 9} if common == 10 else {1, 3}
            require(bool(eligible.intersection(normalized)), "every exceptional gcd has a usable orbit")
            for x in eligible.intersection(normalized):
                i = normalized.index(x)
                if common == 10:
                    k = valuation(local[i], 2)
                    z = local[i] // (5 * 2**k)
                    require(z in (1, 3, 7, 9), "the tame prime cannot twist the required residue units")
                    w = z * 2**(5 * k)
                    if x == 4:
                        require(w == 2**15, "the exceptional C=10 width")
                        first_correction(local[i], w, target)
                    else:
                        c = (target * pow(w, -1, 5)) % 5
                        require(1 <= c <= 4 and w <= 3072, "C=10 CRT correction multiplicity")
                        second_correction(local, w, c, i)
                else:
                    c = {1: 10, 3: 7}[x]
                    w = x * 2**11
                    require((target - c * w) // 44 == {1: 1024, 3: 512}[x], "C=22 residual count")
                    second_correction(local, w, c, i)
                compressed += 1
    require(target // 4 > Fraction(55**2, 4), "all C=2 partitions meet the uniform residual estimate")
    print(f"Degree 110: partition 66+44 excludes 2^15; both transitive identities and {compressed} exceptional corrections pass.")


def check_quadratic_local_example():
    radicands = (-1, 2, -2, 5, -5, 10, -10)

    def dyadic_squareclass(a):
        e = valuation(a, 2)
        return e % 2, (a // 2**e) % 8

    classes = {a: dyadic_squareclass(a) for a in (1, *radicands)}
    require(len(set(classes.values())) == 8, "complete list of dyadic square classes")
    require((9**2 % 41, 17**2 % 41, 13**2 % 41) == (40, 2, 5), "the seven fields split at 41")
    require(dyadic_squareclass(-17) == classes[-1] and pow(-17, 20, 41) == 40,
            "the proposed quadratic field is dyadically Q2(i) and nonsplit at 41")
    surviving = []
    for a, nonsplit in product(classes, (False, True)):
        separately_good = all(a not in (1, u) and nonsplit for u in radicands if u != -1)
        if separately_good:
            surviving.append((a, nonsplit))
    require(surviving == [(-1, True)], "the six separate Brauer tests leave one dyadic/41 pattern")
    require(all(any(pow(a, (p - 1) // 2, p) == 1 for a in (-1, 2, -2)) for p in sp.primerange(3, 1000)),
            "each odd probe has a split factor of the central quotient")
    quadratic_scalars = (Fraction(1, 2), Fraction(0))
    quartic_scalars = (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0))
    require(sum(quadratic_scalars) % 1 == Fraction(1, 2) and sum(quartic_scalars) % 1 == 0,
            "reciprocity obstructs the quadratic scalar but allows the quartic scalar")
    require(dyadic_squareclass(17) == classes[1] and pow(17, 20, 41) == 40,
            "quartic field has two dyadic Q2(i) factors and two degree-two factors at 41")

    t, x = sp.symbols("t x")
    cubic = t**3 + t + 1
    require(all(cubic.subs(t, a) % 2 for a in range(2)), "cubic is unramified of degree three at two")
    expected_frobenius = sp.Poly(13*t**2 + 21*t + 36, t, modulus=41).as_expr()
    require(sp.rem(t**41, cubic, t, modulus=41) == expected_frobenius, "cubic Frobenius congruence modulo 41")
    require(sp.gcd(cubic, t**41 - t, t, modulus=41) == 1, "cubic is irreducible at 41")
    for a, b, c in product(range(2), repeat=3):
        square = sp.rem((a + b*t + c*t**2)**2, cubic, t, modulus=2)
        if square == 1:
            require((a, b, c) == (1, 0, 0), "unit square residue one forces the root into 1+2 O")

    def zero_mod_four(expression):
        remainder = sp.rem(expression, cubic, t, domain=sp.ZZ)
        return all(int(c) % 4 == 0 for c in sp.Poly(remainder, t).all_coeffs())

    for coefficients in product(range(2), repeat=3):
        a, b, c = coefficients
        root = 1 + 2 * (a + b*t + c*t**2)
        require(zero_mod_four(root**2 - 1), "unit squares of residue one are 1 mod 4")
    require(not zero_mod_four(1 + 2*t - 1) and not zero_mod_four(1 + 2*t + 1),
            "the sextic radicand is neither ground unit class mod 4")
    require(sp.resultant(cubic, 1 + 2*t, t) == -3 and pow(-3, 20, 41) == 40,
            "the sextic radicand has nonsquare norm at 41")
    require(sp.expand(8 * cubic.subs(t, (x**2 - 1) / 2)) == x**6 - 3*x**4 + 7*x**2 + 3,
            "sextic elimination identity")
    print("Quadratic obstruction: all 16 dyadic/41 patterns tested; the survivors fail scalar reciprocity.")
    print("Quartic and sextic local calculations replay: both dyadic multiplicities, Frobenius at 41, norm -3.")


def main():
    check_smith()
    check_profile_system()
    check_compression()
    check_monoids_and_actions()
    check_cofactor_plans()
    check_110()
    check_quadratic_local_example()
    print("All index-profile regressions passed.")


if __name__ == "__main__":
    main()
