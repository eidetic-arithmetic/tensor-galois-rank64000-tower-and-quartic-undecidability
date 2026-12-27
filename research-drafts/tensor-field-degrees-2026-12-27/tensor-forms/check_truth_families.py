"""Exact independent checks of the meet-irreducible inverse construction."""

from itertools import combinations, product
from math import isqrt
from random import Random

from truth_families import TruthFamily, convolve, intersection_family, walsh


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def rejected(operation, description):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError(description)


def generate(universe, rows):
    """Literal intersections with the forced empty and full answers."""
    group = {0, universe}
    for row in rows:
        group |= {member & row for member in group}
    return frozenset(group)


def subfamilies(values):
    for mask in range(1 << len(values)):
        yield tuple(value for i, value in enumerate(values) if mask & (1 << i))


def all_small_families(questions):
    universe = (1 << questions) - 1
    for candidate in subfamilies(tuple(range(1, universe))):
        family = frozenset((*candidate, 0, universe))
        if all(a & b in family for a, b in combinations(candidate, 2)):
            yield family


def naive_minimum_rows(questions):
    """Exhaust all possible nontrivial character zero-set collections."""
    universe = (1 << questions) - 1
    cost = {}
    for rows in subfamilies(tuple(range(1, universe))):
        # Empty and full zero sets cost nothing to include: the trivial character
        # already supplies empty, and full is the empty intersection.
        closure = generate(universe, rows)
        cost[closure] = min(cost.get(closure, len(rows)), len(rows))
    return cost


def naive_fourier(distribution, rank):
    answers = []
    for frequency in product((0, 1), repeat=rank):
        # Match the arithmetic character index by writing its least significant bit first.
        index = sum(b << i for i, b in enumerate(frequency))
        value = sum(count * (-1)**sum((a >> i) & bit for i, bit in enumerate(frequency))
                    for a, count in distribution.items())
        answers.append((index, value))
    return tuple(value for _, value in sorted(answers))


def compare_direct(left, right, multiplier, dimension):
    """Recompute equality on output colors as dense XOR sums."""
    for output in range(1 << dimension):
        if sum(n * (left.get(output ^ a, 0) - right.get(output ^ a, 0)) for a, n in multiplier.items()):
            return False
    return True


def audit(family, questions, minimum_rows=None):
    model = TruthFamily(questions, family)
    full = (1 << questions) - 1
    expected_irreducibles = tuple(sorted(a for a in family - {0, full}
                                         if not any(b & c == a for b, c in combinations(family, 2)
                                                    if b != a and c != a)))
    require(model.irreducibles == expected_irreducibles, "independent strict-intersection test for irreducibles")
    for a in expected_irreducibles:
        require(a not in generate(full, family - {a}), "an irreducible is mandatory in every generating collection")
    if minimum_rows is not None:
        require(minimum_rows == len(expected_irreducibles), "the exhaustive minimum number of zero rows is attained")
        require(model.rank == next(d for d in range(model.rank + 1) if (1 << d) - 1 >= minimum_rows),
                "no smaller binary color rank has enough nontrivial character rows")
    require(model.pair_degrees == (2, 2, 2), "uniform pair format")
    require(all(sum(weights.values()) == model.label_count and all(v > 0 for v in weights.values())
                for weights in model.multipliers), "every multiplier has the same positive full-label count")
    if questions:
        colored = set().union(*(multipliers for multipliers in model.multipliers))
        require(colored == set(range(1 << model.rank)), "actual multiplier colors span the claimed dimension")
    signed = [naive_fourier(m, model.rank) for m in model.multipliers]
    require(signed == [walsh(m, model.rank) for m in model.multipliers], "Walsh signs agree with a coordinatewise calculation")
    zero_rows = tuple(sum(1 << i for i, row in enumerate(signed) if row[chi] == 0) for chi in range(1 << model.rank))
    require(zero_rows[0] == 0 and generate(full, zero_rows) == family, "the actual Fourier zero rows give the whole family")
    require(intersection_family(full, zero_rows) == family, "the API reconstructs the family from the Fourier zero rows")
    for c, chi in model.characters.items():
        require(zero_rows[chi] == c, "each irreducible occurs on its assigned nontrivial character")
    for required in range(full + 1):
        direct_closure = full
        for member in family:
            if required & member == required:
                direct_closure &= member
        require(model.closure(required) == direct_closure, "basis closure computes every forced implication")
    for f in family:
        r, s = model.witness(f)
        require(sum(r.values()) == sum(s.values()) == model.label_count, "all witnesses use the common full-label count")
        require(all(v > 0 for v in (*r.values(), *s.values())), "the witness consists of genuine positive lists")
        require(model.agreements(r, s) == f, "direct XOR convolution recovers the prescribed mask")
        observed = sum(1 << i for i, multiplier in enumerate(model.multipliers)
                       if compare_direct(r, s, multiplier, model.rank + 1))
        require(observed == f, "second, dense output-color check of the exact mask")
        for multiplier in model.multipliers:
            p, q = convolve(r, multiplier), convolve(s, multiplier)
            require(sum(p.values()) == sum(q.values()) == model.label_count**2, "product label counts have the same format")
            if f == 0:
                require(not p.keys() & q.keys(), "the external color yields disjoint product supports")
    return model


def check_exhaustive():
    for questions in range(5):
        least = naive_minimum_rows(questions)
        families = list(all_small_families(questions))
        require(set(families) == least.keys(), "independent enumerations agree on every small closure family")
        witnesses = 0
        ranks = set()
        for family in families:
            model = audit(family, questions, least[family])
            ranks.add(model.rank)
            witnesses += len(family)
        print(f"{questions} questions: {len(families)} entire families, {witnesses} direct witnesses, ranks {sorted(ranks)}.")


def check_larger_and_arithmetic():
    rng = Random(96324)
    checks = 0
    runs = 0
    for questions in (5, 6, 7):
        full = (1 << questions) - 1
        families = {generate(full, (rng.randrange(full + 1) for _ in range(1 + i))) for i in range(18)}
        for family in families:
            model = audit(family, questions)
            all_primes = tuple(p for pair in model.places for p in pair)
            require(len(all_primes) == len(set(all_primes)) and all(p > 1 and all(p % n for n in range(2, isqrt(p) + 1))
                        for p in all_primes), "disjoint finite prime supports")
            for a, b in product(range(1 << len(model.places)), repeat=2):
                left = set(model.ramified_places(a))
                right = set(model.ramified_places(b))
                require(len(left) % 2 == 0 and (bool(left) == bool(a)), "reciprocity and independence of Brauer colors")
                require(left ^ right == set(model.ramified_places(a ^ b)), "local invariant sums implement XOR")
                checks += 1
            runs += 1
    print(f"Larger samples: {runs} constructed families and {checks} finite-place color addition checks.")


def check_three_questions():
    model = TruthFamily(3, {0, 1, 2, 4, 7})
    a, b, c = (1 << i for i in range(3))
    require(model.closure(a | b) == a | b | c, "the first two tests jointly imply the third")
    require(not (model.agreements(*model.witness(a)) & c) and not (model.agreements(*model.witness(b)) & c),
            "explicit first-only and second-only witnesses both fail the third question")
    require(model.agreements(*model.witness(c)) == c, "the third test can hold by itself")
    small = tuple({k: v for k, v in enumerate(values) if v} for values in product(range(3), repeat=4) if any(values))
    for left, right in product(small, repeat=2):
        require(model.agreements(left, right) in model.family, "arbitrary small lists cannot violate a joint implication")
    print(f"Three questions: first plus second forces third, each alone fails it, and third can hold alone ({model.label_count} labels).")
    print(f"The implication also passed {len(small)**2} direct comparisons of arbitrary small lists.")


def check_bad_input():
    rejected(lambda: TruthFamily(3, {0, 3, 5, 7}), "a missing actual intersection is rejected")
    rejected(lambda: TruthFamily(2, {0, 1}), "the full answer must occur")
    rejected(lambda: TruthFamily(2, {1, 3}), "the empty answer must occur")
    rejected(lambda: TruthFamily(2, {0, 3, 4}), "out-of-range questions are rejected")
    rejected(lambda: TruthFamily(2, {0, 3}).witness(1), "a witness cannot be requested outside the family")


def main():
    check_exhaustive()
    check_larger_and_arithmetic()
    check_three_questions()
    check_bad_input()
    print("All multiplier truth-family regressions passed.")


if __name__ == "__main__":
    main()
