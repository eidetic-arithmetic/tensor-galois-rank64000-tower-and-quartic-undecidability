"""Exact checks of the equal-degree cancellation-spectrum construction.

Keep local Brauer invariants in Q/Z, enumerate labelled Galois sets and
center embeddings, and evaluate character sums in integral cyclotomic
coordinates. The subgroup checks concern actual direct-product groups;
the large local composita and global fields in the general construction
are supplied by the local and approximation lemmas.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import factorial, gcd, lcm

from sympy import Symbol, cyclotomic_poly

from block_bounds import FiniteGroup
from spectra import Eventual, Spectrum


def permutation_table(order, alternating=False):
    elements = tuple(
        p for p in permutations(range(order))
        if not alternating or sum(p[i] > p[j] for i in range(order) for j in range(i + 1, order)) % 2 == 0
    )
    numbers = {a: i for i, a in enumerate(elements)}
    return tuple(tuple(numbers[tuple(a[j] for j in b)] for b in elements) for a in elements)


def cyclic_table(n):
    return tuple(tuple((a + b) % n for b in range(n)) for a in range(n))


def direct_product(first, second):
    width = len(second)
    return tuple(
        tuple(first[a][c] * width + second[b][d] for c, d in product(range(len(first)), range(width)))
        for a, b in product(range(len(first)), range(width))
    )


def left_cosets(group, ambient, stabilizer):
    unused = set(ambient)
    while unused:
        first = min(unused)
        yield first
        unused.difference_update(group.table[first][s] for s in stabilizer)


def coordinate_orbits(group, acting):
    unseen = set(group.whole)
    answer = []
    while unseen:
        seed = min(unseen)
        orbit = frozenset(group.table[h][seed] for h in acting)
        answer.append(orbit)
        unseen.difference_update(orbit)
    return tuple(answer)


def center_orbits(group, modulus):
    def act(g, word):
        return tuple(word[group.table[group.inverses[g]][j]] for j in range(group.order))

    unaccounted = set(product(range(modulus), repeat=group.order))
    centers = []
    while unaccounted:
        word = min(unaccounted)
        translates = tuple(act(g, word) for g in sorted(group.whole))
        stabilizer = frozenset(g for g in group.whole if translates[g] == word)
        assert len(set(translates)) * len(stabilizer) == group.order
        centers.append((word, stabilizer, translates))
        unaccounted.difference_update(translates)
    return centers


@cache
def cyclotomic(modulus):
    symbol = Symbol("z")
    return tuple(int(v) for v in reversed(cyclotomic_poly(modulus, symbol, polys=True).all_coeffs()))


def root_sum(modulus, histogram):
    polynomial = [histogram[j] for j in range(modulus)]
    relation = cyclotomic(modulus)
    for j in range(modulus - 1, len(relation) - 2, -1):
        leading = polynomial[j]
        if leading:
            start = j - len(relation) + 1
            for i, coefficient in enumerate(relation):
                polynomial[start + i] -= leading * coefficient
    return tuple(polynomial[:len(relation) - 1])


def histogram_product(first, second, modulus):
    out = Counter()
    for (a, u), (b, v) in product(first.items(), second.items()):
        out[(a + b) % modulus] += u * v
    return out


def check_colors():
    group = FiniteGroup(permutation_table(3))
    subgroup_rows = group.subgroups(group.whole)
    probes = embeddings = 0
    for modulus in (2, 3, 4):
        centers = center_orbits(group, modulus)
        for H in subgroup_rows:
            H_orbits = coordinate_orbits(group, H)
            found = {}
            for _, J, words in centers:
                for g in left_cosets(group, group.whole, J):
                    conjugate = group.conjugate(J, g)
                    if not H <= conjugate:
                        continue
                    word = words[g]
                    coarser = coordinate_orbits(group, conjugate)
                    # Restriction of the coarser corestriction separates
                    # each J-orbit into the corresponding H-orbits.
                    via_mackey = tuple(
                        next(word[min(orbit)] for orbit in coarser if fine <= orbit)
                        for fine in H_orbits
                    )
                    direct = tuple(word[min(orbit)] for orbit in H_orbits)
                    assert via_mackey == direct and word not in found
                    found[word] = via_mackey
                    embeddings += 1
            assert set(found.values()) == set(product(range(modulus), repeat=len(H_orbits)))
            words = tuple(found.values())
            frequencies = list(product(range(modulus), repeat=len(H_orbits)))
            if modulus == 4 and len(H) == 1:
                frequencies = frequencies[::97] + [(0,) * len(H_orbits)]
            for frequency in frequencies:
                observed = [0] * modulus
                for word in words:
                    observed[sum(a * b for a, b in zip(word, frequency, strict=True)) % modulus] += 1
                expected = modulus ** len(H_orbits) if not any(frequency) else 0
                assert root_sum(modulus, observed) == (expected,) + (0,) * (len(cyclotomic(modulus)) - 2)
                probes += 1
    print(f"Color marks: {embeddings} center embeddings reconstructed, {probes} exact cyclotomic character sums")


def check_joint_character():
    # The two branches have unrelated support and different periods.
    # Use two H-orbits of K in the first branch and one in the second.
    polynomials = (
        (2, tuple(product(range(2), repeat=2)), 2),
        (3, tuple(product(range(3), repeat=1)), 3),
    )
    marks = {}
    for w, z in product(product(range(2), repeat=2), product(range(3), repeat=1)):
        absolute = 0
        for (modulus, words, fixed_trace), frequency in zip(polynomials, (w, z), strict=True):
            hist = [0] * modulus
            for word in words:
                hist[sum(a * b for a, b in zip(word, frequency, strict=True)) % modulus] += fixed_trace
            value = root_sum(modulus, hist)
            assert all(a == 0 for a in value[1:]) and value[0] >= 0
            absolute += value[0]
        marks[w, z] = absolute
    assert marks[(0, 0), (0,)] == 17
    assert marks[(1, 0), (0,)] == 9
    assert marks[(0, 0), (1,)] == 8
    assert not marks[(1, 0), (1,)]
    assert all(mark + 1 > 0 for mark in marks.values())

    # The same vanishing can be seen in one common cyclotomic ring.
    root = histogram_product(Counter({0: 1, 3: 1}), Counter({0: 1, 2: 1, 4: 1}), 6)
    assert root_sum(6, root) == (0, 0)
    print("Independent branch characters kill the sum jointly; an active color-zero trace prevents cancellation failure")


def primitive_embedding_cases(first, second):
    group = FiniteGroup(direct_product(first, second))
    second_group = FiniteGroup(second)
    width = len(second)
    base_over_K = frozenset(range(width))
    A = tuple(range(len(first)))
    max_subgroups = []
    for H in sorted(group.subgroups(group.whole) - {group.whole}, key=len, reverse=True):
        if not any(H < J for J in max_subgroups):
            max_subgroups.append(H)
    checks = leakage = 0
    for H_F in second_group.subgroups(second_group.whole) - {second_group.whole}:
        core = frozenset.intersection(*(second_group.conjugate(H_F, g) for g in second_group.whole))
        if len(core) != 1:
            continue
        trace_stabilizer = frozenset(a * width + b for a, b in product(A, H_F))
        field_conjugates = {group.conjugate(trace_stabilizer, g) for g in group.whole}
        for H_E in max_subgroups:
            extension = H_E & base_over_K
            embeds = any(extension <= J for J in field_conjugates)
            same_field = H_E in field_conjugates
            checks += 1
            if embeds and not same_field:
                square = (group.order // len(H_E), group.order // len(trace_stabilizer))
                leakage += 1
                yield checks, square
    yield checks, leakage


def check_primitive_fields():
    first = permutation_table(3)
    checks = leaks = 0
    for second in (cyclic_table(2), cyclic_table(3), permutation_table(3), permutation_table(4, True)):
        *exceptions, (tested, leaked) = primitive_embedding_cases(first, second)
        assert len(exceptions) == leaked
        assert all(degrees == (2, 2) for _, degrees in exceptions)
        if len(second) == 2:
            assert leaked == 1
        else:
            assert leaked == 0
        checks += tested
        leaks += leaked
    *cubic_exceptions, (_, leaked) = primitive_embedding_cases(cyclic_table(3), cyclic_table(3))
    assert leaked == 2 and all(degrees == (3, 3) for _, degrees in cubic_exceptions)
    print(f"Primitive trace leakage: {checks} subgroup tests, exactly {leaks} quadratic twist")
    print("Two cubic twists appear if the shared closure has a simple cubic quotient")

    # Actual disjoint S3 closures: x^3-2 and x^3-x-1. At 59 an odd
    # Frobenius in the first closure occurs with total splitting in the second.
    assert all(x ** 3 - 2 for x in (-2, -1, 1, 2))
    assert all(x ** 3 - x - 1 for x in (-1, 1))
    assert (-108) % 59 and (-23) % 59
    assert sum((x ** 3 - 2) % 59 == 0 for x in range(59)) == 1
    assert sum((x ** 3 - x - 1) % 59 == 0 for x in range(59)) == 3
    print("At 59 the two explicit S3 cubics have Frobenius types 1+2 and 1+1+1")


def positive_partitions(n, minimum=1):
    if n == 0:
        yield ()
    for a in range(minimum, n + 1):
        for tail in positive_partitions(n - a, a):
            yield (a, *tail)


def square_class(prime, representative):
    valuation = 0
    while representative % prime == 0:
        representative //= prime
        valuation += 1
    unit = representative % 8 if prime == 2 else pow(representative, (prime - 1) // 2, prime)
    return valuation % 2, unit


def check_local_arithmetic():
    # At 2 the compositum of all quadratic Q_2-fields has order 8
    # (square classes generated by -1, 2, 5). At 3 the analogous order
    # is 4. Both local actions fit a common S8 via regular copies.
    for p, generators in ((2, (-1, 2, 5)), (3, (3, 2))):
        classes = set()
        for choices in product((0, 1), repeat=len(generators)):
            representative = 1
            for base, include in zip(generators, choices, strict=True):
                representative *= base ** include
            classes.add(square_class(p, representative))
        assert len(classes) == (8 if p == 2 else 4)
    order = factorial(8)
    for delay_degree, modulus, prime in ((8, 2, 2), (4, 3, 3), (8, 4, 2)):
        delay_places = order // delay_degree
        invariant_inventory = (
            (delay_places, Fraction(1, prime)), (delay_places, Fraction(-1, prime)),
            (order, Fraction(1, modulus)), (order, Fraction(-1, modulus)),
        )
        assert sum(count * value for count, value in invariant_inventory) == 0
        assert lcm(*(value.denominator for _, value in invariant_inventory)) == modulus
    count = 0
    for c, modulus in product((1, 2, 3), (2, 3, 4)):
        for n in range(1, 29):
            for d in range(1, n + 1):
                if n % d or d % c:
                    continue
                for degrees in positive_partitions(d // c):
                    split = all(degree % modulus == 0 for degree in degrees)
                    assert not split or n % (c * modulus) == 0
                    count += 1
    assert 6 % 2 == 0 and 6 % (2 * 2) != 0
    assert not any(all(d % 2 == 0 for d in ds) for ds in positive_partitions(6 // 2))
    print(f"Brauer inventories balance; {count} local partitions test the cg divisibility bound")


def check_shared_delay():
    periods = (2, 6, 3)
    primes = (2, 2, 3)

    def evaluate(vector, places):
        return sum((vector.get(place, Fraction(0)) for place in places), Fraction(0)) % 1

    def root_factor(modulus, value):
        phase = value * modulus
        assert phase.denominator == 1
        return root_sum(modulus, Counter(j * phase.numerator % modulus for j in range(modulus)))

    # At degrees <=N all B_p survive unchanged. Private coordinates
    # can all disappear: the first two surviving classes may coincide.
    early = tuple({("delay", p, j): Fraction(1, p) for j in range(p)} for p in primes)
    assert early[0] == early[1]
    assert all(sum(vector.values()) % 1 == 0 for vector in early)
    shared = tuple(("delay", p, 0) for p in sorted(set(primes)))
    assert all(not any(root_factor(g, evaluate(vector, shared)))
               for g, vector in zip(periods, early, strict=True))

    # For a divisor obstruction above N, use just one coordinate
    # of the still-private denominator-g place in each branch.
    late = tuple({**vector, ("private", j, 0): Fraction(1, g), ("private", j, 1): Fraction(-1, g)}
                 for j, (g, vector) in enumerate(zip(periods, early, strict=True)))
    private = tuple(("private", j, 0) for j in range(len(periods)))
    assert all(not any(root_factor(g, evaluate(vector, private)))
               for g, vector in zip(periods, late, strict=True))
    print("Shared delay places: one character kills both coincident early classes; private degree places work late")


def check_exception_spectra():
    examples = (
        Spectrum.single((2,), (2,)),
        Spectrum(Eventual((4,), (4,)), Eventual((), (12,)), Eventual()),
        Spectrum(Eventual((3, 4), (3, 4)), Eventual((3,), (3, 6, 8, 20)),
                 Eventual((3,), (3, 6, 9, 20))),
    )
    checked = 0
    for spectrum in examples:
        bounds = {2: 8, 3: 4}
        fixed = dict(spectrum.fixed(bounds))
        cutoff = max(fixed)
        # There can be holes above max(fixed) but below a certified
        # delayed cutoff. Start the tail test at the latter instead.
        tail_cutoff = max(t.cutoff(bounds[t.p]) for t in spectrum.tails())
        for n in range(1, max(cutoff, tail_cutoff) + 41):
            known_D = any(n % d == 0 for d in fixed)
            known_P = fixed.get(n) in ("alternating", "symmetric")
            known_S = fixed.get(n) == "symmetric"
            for t in spectrum.tails():
                assert not (n > t.N and n % (t.c * t.g) == 0) or n in spectrum.D
                if t.c == 1 and n > t.N and n % t.g == 0:
                    assert n in spectrum.S
                if n > t.cutoff(bounds[t.p]) and n % (t.c * t.g) == 0:
                    known_D = True
                    known_P |= t.c == 1
                    known_S |= t.c == 1
            assert (known_D, known_P, known_S) == tuple(n in x for x in (spectrum.D, spectrum.P, spectrum.S))
            checked += 1
    print(f"Delayed and fixed field types realize {checked} degree rows in three joint spectra")


if __name__ == "__main__":
    check_colors()
    check_joint_character()
    check_primitive_fields()
    check_local_arithmetic()
    check_shared_delay()
    check_exception_spectra()
