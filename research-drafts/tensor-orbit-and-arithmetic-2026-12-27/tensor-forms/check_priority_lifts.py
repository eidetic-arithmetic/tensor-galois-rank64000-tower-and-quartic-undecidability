"""Exact free-word and Magnus replays for the weighted priority lift."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from random import Random

from loop_replays import magnus
from marginal_replays import finverse, free_reduce
from priority_lifts import PriorityLifts, charged_slots


def join(left, right):
    """Find the equivalence closure by repeated expansion from each letter."""
    result = []
    for first in range(len(left)):
        component = {first}
        while True:
            reached = component | {j for a in component for j in range(len(left))
                                   if left[a] == left[j] or right[a] == right[j]}
            if reached == component:
                break
            component = reached
        result.append(min(component))
    return tuple(result)


def reading_expansion(reading):
    """Express raw Magnus variables in a fixed basis adapted to one reading."""
    representatives = {name: reading.index(name) for name in reading}

    @cache
    def expand(raw):
        choices = []
        for letter in raw:
            representative = representatives[reading[letter]]
            base = ((representative, 0),)
            choices.append(base if letter == representative else (*base, (letter, 1)))
        return tuple((basis, 1 + sum(mark for _, mark in basis)) for basis in product(*choices))

    return expand


def reading_magnus(word, expand, cutoff):
    """Multiply truncated series after the separate reading-basis change."""
    value = {(): 1}
    for raw, sign in word:
        linear = expand(raw)
        next_value = Counter(value)
        power = value
        for exponent in range(1, (1 if sign == 1 else cutoff) + 1):
            appended = Counter()
            for sequence, coefficient in power.items():
                remaining = cutoff - sum(weight for _, weight in sequence)
                for letter in linear:
                    if letter[1] <= remaining:
                        appended[sequence + (letter,)] += coefficient
            power = {term: c for term, c in appended.items() if c}
            if not power:
                break
            for term, coefficient in power.items():
                next_value[term] += coefficient * sign**exponent
        value = {term: c for term, c in next_value.items() if c}
    return value


def path_counts(path):
    return Counter(letter.label for letter in path)


def inversion():
    partitions = ((0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0))
    rng = Random(40)
    raw_count = path_count = lift_checks = word_count = flips = 0
    for rows in product(partitions, repeat=3):
        order = tuple(rng.sample(range(3), 3))
        q = (2, *rng.choices((1, 2, 3), k=2))
        machine = PriorityLifts(rows, q, 2, letter_order=order)
        paths = tuple(machine.paths())
        raw_words = tuple(product(range(3), repeat=2))
        expansions = tuple(map(reading_expansion, rows))
        assert len(set(paths)) == len(raw_words)

        for raw in raw_words:
            active = tuple((p, 1) for p in paths if all(a in step.support for a, step in zip(raw, p)))
            assert machine.encode_generator(raw) == active
            assert machine.lift(active) == ((raw, 1),)
            raw_count += 1
        for path in paths:
            lifted = machine.lift_generator(path)
            assert machine.encode(lifted) == ((path, 1),)
            path_count += 1
            counts = path_counts(path)
            for i, expand in enumerate(expansions):
                assert reading_magnus(lifted, expand, counts[i]) == {(): 1}
                lift_checks += 1
            prefix_counts = [0] * len(q)
            for step in path[:-1]:
                before = machine.priority(prefix_counts)
                if step.label is not None:
                    prefix_counts[step.label] += 1
                flips += before != machine.priority(prefix_counts)

        for _ in range(4):
            word = free_reduce((rng.choice(raw_words), rng.choice((-1, 1))) for _ in range(9))
            assert machine.lift(machine.encode(word)) == word
            v = free_reduce((rng.choice(paths), rng.choice((-1, 1))) for _ in range(5))
            assert machine.encode(machine.lift(v)) == v
            word_count += 2

    empty = PriorityLifts(((0,), (0,)), (2, 1), 0)
    assert empty.lift(empty.encode((((), -1),))) == (((), -1),)
    assert flips > 0
    print(f"{raw_count} raw generators, {path_count} path generators and {word_count} signed words invert exactly")
    print(f"{lift_checks} independent Magnus weight checks, with {flips} prefix-priority reversals")


def charging():
    cases = (
        (((0, 1, 2), (0, 0, 1), (0, 1, 1)), (3, 2, 3), 3, (0, 1, 2)),
        (((0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2)), (2, 3, 1), 2, (2, 1, 3, 0)),
        (((0, 1), (0, 0), (0, 0)), (3, 2, 1), 4, (1, 0)),
        (((0, 0, 1, 1), (0, 1, 0, 2), (0, 1, 1, 0), (0, 0, 0, 1)), (3, 1, 2, 3), 2, (3, 2, 1, 0)),
    )
    prefixes = bounds = equalities = lists = bad_lists = 0
    for rows, q, length, order in cases:
        machine = PriorityLifts(rows, q, length, letter_order=order)
        paths = tuple(machine.paths())
        joins = tuple(join(rows[0], row) for row in rows[1:])
        charge_count = {}
        counts = {path: path_counts(path) for path in paths}
        for path in paths:
            for i, reading in enumerate(joins, 1):
                charges = charged_slots(path, reading)
                direct = tuple(j for j, step in enumerate(path) if any(
                    reading[a] == reading[b] and (a in step.support) != (b in step.support)
                    for a, b in product(range(len(order)), repeat=2)
                ))
                assert charges == direct
                charge_count[path, i] = len(charges)
                prior_counts = [0] * len(q)
                for position, letter in enumerate(path):
                    if position in charges:
                        before_i = machine.priority(prior_counts)
                        assert letter.label is not None and before_i.index(letter.label) <= before_i.index(i)
                        prefixes += 1
                    if letter.label is not None:
                        prior_counts[letter.label] += 1
                bound = counts[path][0] + Fraction(sum(q[1:]) * (counts[path][i] + 1), q[i]) - 1
                assert len(charges) <= bound
                equalities += len(charges) == bound
                bounds += 1

        # Counts, charges and failure of the target condition are symmetric
        # in the factors, so multisets exhaust the ordered monomial tests.
        for degree in range(1, q[0] + 1):
            for factors in combinations_with_replacement(paths, degree):
                lists += 1
                kappa = sum(counts[path][0] for path in factors)
                for i in range(1, len(q)):
                    marks = sum(counts[path][i] for path in factors)
                    if degree + kappa <= q[0] and degree + marks <= q[i]:
                        charged = sum(charge_count[path, i] for path in factors)
                        assert degree + charged <= sum(q) - degree < sum(q)
                        bad_lists += 1
    assert equalities and bad_lists
    print(f"{prefixes} charged-slot priorities and {bounds} path bounds hold, {equalities} at equality")
    print(f"{lists} path multisets cover {bad_lists} deficient reading tests, all charging weight strictly below N")


def cube(alternatives):
    """Build a raw word directly by nested multiplicative differences."""
    partial = {bits: ((tuple(pair[bit] for pair, bit in zip(alternatives, bits)), 1),)
               for bits in product((0, 1), repeat=len(alternatives))}
    for n in range(1, len(alternatives) + 1):
        partial = {tail: free_reduce(finverse(partial[(0,) + tail]) + partial[(1,) + tail])
                   for tail in product((0, 1), repeat=len(alternatives) - n)}
    return partial[()]


def bad_monomials(machine, word):
    bad = {}
    for term, coefficient in magnus(machine.encode(word), machine.q[0]).items():
        if not term:
            continue
        total = Counter(letter.label for path in term for letter in path)
        if len(term) + total[0] <= machine.q[0] and any(
            len(term) + total[i] <= machine.q[i] for i in range(1, len(machine.q))
        ):
            bad[term] = coefficient
    return bad


def magnus_examples():
    rows = ((0, 1), (0, 0), (0, 0))
    q = (1, 2, 1)
    weighted = PriorityLifts(rows, q, 3)
    fixed = PriorityLifts(rows, q, 3, weighted=False)
    word = cube(((0, 1),) * 3)
    for row in rows[1:]:
        expand = reading_expansion(join(rows[0], row))
        assert reading_magnus(word, expand, sum(q) - 1) == {(): 1}
        assert reading_magnus(word, expand, sum(q)) != {(): 1}
    plain_bad = bad_monomials(fixed, word)
    assert len(plain_bad) == 1
    (term, coefficient), = plain_bad.items()
    first, = term
    assert coefficient == 1 and path_counts(first)[1] == 3
    assert 1 + len(charged_slots(first, join(rows[0], rows[2]))) == sum(q)
    assert not bad_monomials(weighted, word)
    print("fixed priorities fail at N=4 on an exact-depth cube; weighted priorities pass the same word")

    rows = ((0, 0, 1), (0, 1, 1), (0, 1, 2))
    q = (3, 2, 2)
    machine = PriorityLifts(rows, q, 3, letter_order=(1, 2, 0))
    left = cube(((0, 1), (0, 1), (0, 1)))
    right = cube(((1, 0), (0, 1), (1, 0)))
    commutator = free_reduce(left + right + finverse(left) + finverse(right))
    assert commutator and machine.lift(machine.encode(commutator)) == commutator
    joins = tuple(join(rows[0], reading) for reading in rows[1:])
    assert joins[0] != joins[1]
    for reading in joins:
        assert reading_magnus(commutator, reading_expansion(reading), sum(q) - 1) == {(): 1}
    expansion = magnus(machine.encode(commutator), q[0])
    assert any(len(term) > 1 for term in expansion)
    assert not bad_monomials(machine, commutator)
    print("a noncommuting cube commutator passes the Magnus test at two distinct joins")


if __name__ == "__main__":
    inversion()
    charging()
    magnus_examples()
