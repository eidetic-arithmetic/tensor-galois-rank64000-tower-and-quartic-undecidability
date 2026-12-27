"""Cross-check the sufficient letter tests without assuming path solvability."""

from itertools import combinations, permutations, product
from random import Random

from pattern_tests import (
    Comparison, Diagram, Prescription, Reading, arity, assess, blocks, check,
    cut_candidates, join, maximal, meet, partition, prepare, source_partitions,
    synchronized_blocks,
)


def fan_out(rows, functions, *, prescribed=()):
    alphabets = [tuple(rows)]
    equations = []
    for j, function in enumerate(functions):
        values = tuple(function(row) for row in rows)
        image = tuple(dict.fromkeys(values))
        occurrence = Reading(0, values)
        if j in prescribed:
            equations.append(Prescription(occurrence, ("opaque path", j)))
        else:
            equations.append(Comparison(occurrence, Reading(len(alphabets), image)))
            alphabets.append(image)
    return Diagram(tuple(alphabets), tuple(equations))


def trace_rules(certificate):
    rules = []
    while certificate is not None:
        rules.append((certificate.rule, certificate.rank))
        certificate = certificate.next
    return rules


def triangle():
    rows = tuple((a, b, c, u, v, w) for a, b, c, u, v, w in product((0, 1), repeat=6) if a + b + c <= 1)
    projections = (lambda x: (x[0], x[1], x[3]), lambda x: (x[1], x[2], x[4]), lambda x: (x[2], x[0], x[5]))
    diagram = fan_out(rows, projections)
    state = prepare(diagram)
    masks = maximal(source_partitions(state)[0])
    assert tuple(map(arity, masks)) == (6, 6, 6)
    assert all(arity(join(p, q)) == 2 for p, q in combinations(masks, 2))
    for a, b, c in permutations(masks):
        assert arity(join(c, meet((a, b)))) == 3
        assert join(c, meet((a, b))) not in (join(c, a), join(c, b))
    result = assess(diagram)
    assert result["ternary"] is result["pair_descent"] is None
    assert result["distinct_joins"] and result["cuts"]
    assert trace_rules(result["cuts"]) == [("joint_cut", 6)] * 3 + [("reduce_ready", 6), ("rank", 3)]

    # Adding the shared pair as an occurrence creates a distinct-joins
    # obstruction without spoiling the width reduction.
    augmented = fan_out(rows, projections + (lambda x: x[:2],))
    result = assess(augmented)
    assert result["pair_descent"] is result["distinct_joins"] is None
    assert result["cuts"]
    print(f"Shared-pair triangle: {len(rows)} letters, rank 6; all six orders miss the last joint cut")
    print("  three joint cuts reduce to rank 3; an added shared-pair reading defeats distinct joins while cuts still pass")


def mechanism_differences():
    cuts3 = ((0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2))
    ternary = fan_out(tuple(range(4)), tuple(lambda x, f=f: f[x] for f in cuts3))
    assert check(ternary, "pairs_legacy") is None
    assert check(ternary, "ternary") and trace_rules(check(ternary, "pair_descent")) == [("rank", 3)]
    print("Rank three: three unrelated ternary cuts fail legacy pair descent and pass its current terminal case")

    # Genuine projection blocks of ranks 5 and 4 survive the first step.
    pairs = fan_out(tuple(range(5)), (lambda i: i, lambda i: min(i, 3)))
    assert trace_rules(check(pairs, "pairs_legacy")) == [("pair_descent", 5), ("pair_descent", 4), ("rank", 0)]
    print("Legacy pair descent: a genuine rank-5 diagram reduces through rank 4 to rank 0")

    # Three pairwise binary joins are identical. Any two full readings
    # determine the third, so none of the highest-rank cuts is allowed.
    rows = tuple(product((0, 1), repeat=3))
    identity_join = fan_out(rows, (lambda x: (x[0], x[1]), lambda x: (x[0], x[2]), lambda x: (x[0], x[1] ^ x[2])))
    assert check(identity_join, "distinct_joins")
    assert check(identity_join, "cuts") is check(identity_join, "pair_descent") is None
    print("Distinct joins: a common binary bit certifies a rank-4 system with no admissible cut")

    # All pairwise joins are trivial, but the two-tuple on either side of
    # a singleton cut recovers the full opposite reading. Independent cuts
    # work where a joint-only implementation cannot even start.
    rows = tuple(product(range(4), repeat=2))
    independent = fan_out(rows, (lambda x: x[0], lambda x: x[1], lambda x: (x[0] + x[1]) % 4))
    state = prepare(independent)
    options = tuple(cut_candidates(state, 0, maximal(source_partitions(state)[0])))
    assert options and {rule for _, rule, _ in options} == {"independent_cut"}
    assert sum(rule == "independent_cut" for rule, _ in trace_rules(check(independent, "cuts"))) == 2
    reordered = Diagram(independent.alphabets, tuple(reversed(independent.equations)))
    assert all(bool(a) == bool(b) for a, b in zip(assess(independent).values(), assess(reordered).values()))
    print("Independent cuts: cyclic addition passes, although every joint cut is too large")


def palettes_and_prescriptions():
    alphabet = tuple(range(4))
    layer = Comparison(Reading(0, alphabet), Reading(1, alphabet))
    a = (0, 0, 1, 2)
    b = (0, 1, 1, 2)
    low = Comparison(Reading(0, a), Reading(2, (0, 1, 2)))
    high = Comparison(Reading(1, b), Reading(3, (0, 1, 2)))
    alphabets = (alphabet, alphabet, tuple(range(3)), tuple(range(3)))
    original = Diagram(alphabets, (layer, low, high))
    def maximal_block(diagram):
        return next(block for block in synchronized_blocks(diagram) if (0, alphabet) in block.symbols)

    base = maximal_block(original)
    assert base.letters == tuple((i, i) for i in alphabet)
    assert check(original, "distinct_joins") is None
    # A prescription counts regardless of its spelling and never shrinks
    # the potential common palette used by the distinct-joins criterion.
    for path in ((), (3,), "any opaque prescribed path"):
        prescribed = Diagram(alphabets, original.equations + (Prescription(Reading(0, alphabet), path),))
        block = maximal_block(prescribed)
        assert block.constant and block.prescribed and block.letters == base.letters
        assert check(prescribed, "distinct_joins") is None
    returning = Comparison(Reading(0, alphabet), Reading(0, (1, 0, 2, 3)))
    narrowed = Diagram(alphabets, original.equations + (returning,))
    assert maximal_block(narrowed).letters == ((2, 2), (3, 3))
    assert check(narrowed, "distinct_joins")
    empty = Diagram((alphabet,), (Comparison(Reading(0, alphabet), Reading(0, (1, 0, 3, 2))),))
    empty_block = synchronized_blocks(empty)[0]
    assert empty_block.constant and not empty_block.prescribed and not empty_block.letters
    assert check(empty, "cuts")

    partial_images = Diagram((alphabet, alphabet), (
        Comparison(Reading(0, ("a", "b", "c", "d")), Reading(1, ("b", "a", "e", "d"))),
    ))
    assert synchronized_blocks(partial_images)[0].letters == ((0, 1), (1, 0), (3, 3))
    assert check(Diagram(partial_images.alphabets, partial_images.equations + (
        Prescription(Reading(0, ("a", "b", "c", "d")), (4, -1, 2)),
    )), "cuts")
    print("Common palettes: failed block-level joins become valid after a true return narrows the alphabet")
    print("  three prescribed spellings retain all four potential letters; empty and partially overlapping blocks checked")


def all_occurrence_choices():
    # A shared coarse letter partition is used at two separate occurrences.
    # Assign its two occurrences independently to either side of a cut.
    rows = tuple(product((0, 1), repeat=3))
    diagram = fan_out(rows, (lambda x: (x[0], x[1]), lambda x: (x[0], x[2]), lambda x: x[0], lambda x: x[0]))
    state = prepare(diagram)
    candidates = tuple(cut_candidates(state, 0, maximal(source_partitions(state)[0])))
    assert len(candidates) == 4
    assert {record[3][2:] for _, _, record in candidates} == set(product((0, 1), repeat=2))
    assert all(rule == "joint_cut" for _, rule, _ in candidates)
    print("Choice enumeration: the two eligible occurrences of a coarse map are assigned independently in all four ways")


def brute_palette_crosscheck():
    rng = Random(684)
    checked = 0
    for _ in range(96):
        sizes = tuple(rng.choice((2, 3, 4)) for _ in range(3))
        equations = []
        for _ in range(5):
            i, j = (rng.randrange(3) for _ in range(2))
            f = Reading(i, tuple(rng.choices(range(4), k=sizes[i])))
            if rng.randrange(5):
                g = Reading(j, tuple(rng.choices(range(4), k=sizes[j])))
                equations.append(Comparison(f, g))
            else:
                equations.append(Prescription(f, "opaque"))
        diagram = Diagram(tuple(tuple(range(n)) for n in sizes), tuple(equations))
        state = prepare(diagram)
        for block in blocks(state):
            expected = []
            for values in product(*(range(arity(q)) for _, q in block.symbols)):
                mapping = dict(zip(block.symbols, values))
                legal = True
                for eq in state.equations:
                    keys = tuple((i, partition(images)) for i, images in eq)
                    if keys[0] not in mapping or len(eq) == 1:
                        continue
                    a, b = (images[q.index(mapping[i, q])] for (i, images), (_, q) in zip(eq, keys))
                    if a != b:
                        legal = False
                        break
                if legal:
                    expected.append(values)
            assert block.letters == tuple(expected)
            checked += 1
    print(f"Common-letter propagation agrees with independent Cartesian enumeration on {checked} seeded blocks")


if __name__ == "__main__":
    triangle()
    mechanism_differences()
    palettes_and_prescriptions()
    all_occurrence_choices()
    brute_palette_crosscheck()
