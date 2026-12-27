"""Exact adversarial checks for the slot-face retraction of formal patterns."""

from collections import Counter
from functools import cache
from itertools import permutations, product
from random import Random

from loop_replays import Schreier, commutator, congruent
from marginal_replays import inverse, substitute
from word_marginals import reduce_word


def length(pattern):
    return sum(map(len, pattern))


@cache
def faces(pattern):
    """Give component, local offset, and first global slot of each face."""
    offset = 1
    output = []
    for component, string in enumerate(pattern):
        output.extend((component, j, offset + j) for j, (a, b) in enumerate(zip(string, string[1:])) if a == -b)
        offset += len(string)
    return tuple(output)


@cache
def omission(pattern, face):
    component, j, first = face
    string = pattern[component]
    smaller = pattern[:component] + (string[:j] + string[j + 2:],) + pattern[component + 1:]
    remaining = tuple(j for j in range(1, length(pattern) + 1) if j not in (first, first + 1))
    return smaller, remaining


def closure(patterns):
    pending = list(patterns)
    seen = set(pending)
    for pattern in pending:
        for face in faces(pattern):
            smaller, _ = omission(pattern, face)
            if smaller not in seen:
                seen.add(smaller)
                pending.append(smaller)
    return sorted(seen, key=lambda p: (length(p), p))


def identity_tags(colors):
    return tuple((c, (c,)) for c in sorted(colors))


@cache
def alphabet(colors, presentation):
    """Order the alphabet of products of fibers, including repeated factors."""
    return tuple((tag, entries) for tag, requirements in presentation for entries in product(*(
        tuple(i for i, color in enumerate(colors, 1) if color == wanted) for wanted in requirements
    )))


@cache
def pattern_alphabet(pattern, presentation):
    return alphabet(tuple(abs(c) for string in pattern for c in string), presentation)


def induced(before, after, slots):
    order = {key: j for j, key in enumerate(after, 1)}
    return {i: order[tag, tuple(slots[j] for j in entries)] for i, (tag, entries) in enumerate(before, 1)}


def map_string(string, letters):
    return tuple(letters[abs(x)] if x > 0 else -letters[abs(x)] for x in string)


@cache
def face_maps(pattern, face, presentation):
    smaller, remaining = omission(pattern, face)
    before = pattern_alphabet(pattern, presentation)
    after = pattern_alphabet(smaller, presentation)
    _, _, first = face
    merge = {j: j for j in range(1, length(pattern) + 1)}
    merge[first + 1] = first
    return smaller, induced(before, before, merge), induced(after, before, dict(enumerate(remaining, 1)))


def correct_row(pattern, value, earlier, presentation, *, reverse=False, audit=None):
    processed = []
    for face in reversed(faces(pattern)) if reverse else faces(pattern):
        smaller, merge, include = face_maps(pattern, face, presentation)
        wanted = substitute(earlier[smaller], include)
        value = reduce_word(wanted + inverse(substitute(value, merge)) + value)
        if audit is not None:
            assert substitute(value, merge) == wanted
            for previous, target, e in processed:
                assert substitute(value, previous) == target
                overlap = e[0] == face[0] and abs(e[1] - face[1]) == 1
                audit["overlap" if overlap else "disjoint"] += 1
            processed.append((merge, wanted, face))
    return value


def retract(rows, presentation, *, reverse=False, audit=None):
    result = {}
    for pattern in sorted(rows, key=lambda p: (length(p), p)):
        result[pattern] = correct_row(pattern, reduce_word(rows[pattern]), result, presentation,
                                      reverse=reverse, audit=audit)
    return result


def compatibility_failures(rows, presentation):
    broken = []
    for pattern, value in rows.items():
        for face in faces(pattern):
            smaller, merge, include = face_maps(pattern, face, presentation)
            if substitute(value, merge) != substitute(rows[smaller], include):
                broken.append((pattern, face))
    return broken


class Evaluator:
    """Extend compatible rows lazily and evaluate by the actual slot letters."""

    def __init__(self, rows, presentation):
        if compatibility_failures(rows, presentation):
            raise ValueError("initial rows violate a face equation")
        self.rows = dict(rows)
        self.presentation = presentation

    def value(self, pattern):
        if pattern not in self.rows:
            for face in faces(pattern):
                self.value(omission(pattern, face)[0])
            self.rows[pattern] = correct_row(pattern, (), self.rows, self.presentation)
        return self.rows[pattern]

    def take(self, inputs, colors):
        pattern = tuple(map_string(word, colors) for word in inputs)
        letters = dict(enumerate((abs(x) for word in inputs for x in word), 1))
        before = pattern_alphabet(pattern, self.presentation)
        after = alphabet(tuple(colors[j] for j in range(1, len(colors) + 1)), self.presentation)
        return substitute(self.value(pattern), induced(before, after, letters))


def tagged_to_single(pattern, presentation, selection, target):
    before = pattern_alphabet(pattern, presentation)
    after = {key: j for j, key in enumerate(pattern_alphabet(pattern, target), 1)}
    requirements = dict(presentation)
    return {i: after[requirements[tag][selection[tag]], (slots[selection[tag]],)]
            for i, (tag, slots) in enumerate(before, 1)}


def random_rows(patterns, presentation, rng):
    rows = {}
    for p in patterns:
        choices = tuple(j for i in range(len(pattern_alphabet(p, presentation))) for j in (i + 1, -i - 1))
        rows[p] = reduce_word(rng.choices(choices, k=rng.randrange(6))) if choices else ()
    return rows


def partition_reading(pattern, presentation, partition):
    return {i: partition[tag] for i, (tag, _) in enumerate(pattern_alphabet(pattern, presentation), 1)}


def restricted_join(first, second, present):
    classes = {color: color for color in present}
    for a, b in product(present, repeat=2):
        if first[a] == first[b] or second[a] == second[b]:
            earlier, new = classes[b], classes[a]
            classes = {c: new if value == earlier else value for c, value in classes.items()}
    return classes


def overlap_and_order():
    presentation = identity_tags((1,))
    blank, short, long = ((),), ((1, -1),), ((1, -1, 1, -1),)
    rows = {blank: (), short: (1, -2), long: ()}
    corrected = retract(rows, presentation, audit=Counter())
    assert corrected[long] == (1, -2, 3, -4)
    assert not compatibility_failures(corrected, presentation)
    reversed_rows = retract(rows, presentation, reverse=True)
    assert reversed_rows[long] == (3, -4)
    assert compatibility_failures(reversed_rows, presentation) == [(long, (0, 1, 2)), (long, (0, 2, 3))]
    assert len(faces(short)) == 1 and len(faces(blank)) == 0
    print("reversing the face order already fails on the four-slot alternating loop")


def exhaustive_patterns_and_tags():
    loops = [word for n in range(5) for word in product((-2, -1, 1, 2), repeat=n) if not reduce_word(word)]
    patterns = closure((a, b) for a, b in product(loops, repeat=2) if len(a) + len(b) <= 6)
    target = identity_tags((1, 2))
    presentation = ((7, (1, 2)), (8, (1, 1)), (9, (2,)), (10, (2, 1, 2)))
    rng = Random(551)
    audit = Counter()
    for _ in range(5):
        rows = random_rows(patterns, presentation, rng)
        corrected = retract(rows, presentation, audit=audit)
        assert not compatibility_failures(corrected, presentation)
        assert corrected == retract(corrected, presentation)
        for choices in product((0, 1), repeat=3):
            selection = dict(zip((7, 8, 10), choices)) | {9: 0}
            maps = {p: tagged_to_single(p, presentation, selection, target) for p in patterns}
            before = {p: substitute(rows[p], maps[p]) for p in patterns}
            after = {p: substitute(corrected[p], maps[p]) for p in patterns}
            assert after == retract(before, target)
    print(f"{len(patterns)} exhaustive bounded patterns, {audit['overlap']} overlapping and {audit['disjoint']} disjoint prior faces survive")
    print("idempotence and 40 coordinate-selection maps hold for a tagged alphabet with repeated coordinates and empty fibers")

    strings = [word for n in range(5) for word in product((-2, -1, 1, 2), repeat=n)]
    arbitrary = closure((a, b) for a, b in product(strings, repeat=2) if len(a) + len(b) <= 4)
    audit = Counter()
    rows = random_rows(arbitrary, target, rng)
    corrected = retract(rows, target, audit=audit)
    assert not compatibility_failures(corrected, target)
    assert corrected == retract(corrected, target)
    print(f"{len(arbitrary)} unrestricted patterns, {audit['overlap']} overlapping and {audit['disjoint']} disjoint prior faces survive")


def color_transport_and_actual_maps():
    presentation = identity_tags((1, 2))
    rng = Random(552)
    patterns = closure((((1, -1, 1, -1), (2, -2)), ((2, 1, -1, -2), (1, -1))))
    raw = random_rows(patterns, presentation, rng)
    corrected = retract(raw, presentation)
    swap = {1: 2, 2: 1}
    transported_raw = {}
    transported_corrected = {}
    for p in patterns:
        target = tuple(map_string(string, swap) for string in p)
        target_index = {key: i for i, key in enumerate(pattern_alphabet(target, presentation), 1)}
        change = {i: target_index[swap[tag], slots] for i, (tag, slots) in enumerate(pattern_alphabet(p, presentation), 1)}
        transported_raw[target] = substitute(raw[p], change)
        transported_corrected[target] = substitute(corrected[p], change)
    assert transported_corrected == retract(transported_raw, presentation)

    source_colors = {1: 1, 2: 1, 3: 2, 4: 2}
    target_colors = {1: 1, 2: 2, 3: 2}
    letter_map = {1: 1, 2: 1, 3: 2, 4: 3}
    source = alphabet(tuple(source_colors.values()), presentation)
    target = alphabet(tuple(target_colors.values()), presentation)
    output_map = induced(source, target, letter_map)
    transported = Evaluator(transported_corrected, presentation)
    evaluate = Evaluator(corrected, presentation)
    created_cancellations = 0
    for _ in range(120):
        a, b = (rng.choice((1, 2)) for _ in range(2))
        c, d = (rng.choice((3, 4)) for _ in range(2))
        inputs = ((a, c, -d, -b), (c, -d))
        position = rng.randrange(len(inputs[0]) + 1)
        inserted = rng.choice((1, -2, 3, -4))
        with_backtrack = (inputs[0][:position] + (inserted, -inserted) + inputs[0][position:], inputs[1])
        source_normal = tuple(map(reduce_word, inputs))
        mapped = tuple(map_string(w, letter_map) for w in source_normal)
        target_normal = tuple(map(reduce_word, mapped))
        created_cancellations += mapped != target_normal
        answer = evaluate.take(with_backtrack, source_colors)
        assert answer == evaluate.take(source_normal, source_colors)
        assert substitute(answer, output_map) == evaluate.take(mapped, target_colors)
        assert substitute(answer, output_map) == evaluate.take(target_normal, target_colors)
        swapped_colors = {x: swap[c] for x, c in source_colors.items()}
        original_alphabet = alphabet(tuple(source_colors.values()), presentation)
        swapped_index = {key: j for j, key in enumerate(alphabet(tuple(swapped_colors.values()), presentation), 1)}
        change = {j: swapped_index[swap[tag], slots] for j, (tag, slots) in enumerate(original_alphabet, 1)}
        assert substitute(answer, change) == transported.take(with_backtrack, swapped_colors)
    assert created_cancellations > 0
    print(f"color transport and actual-letter naturality hold in 120 cases, including {created_cancellations} new cancellations")


def relative_congruences():
    presentation = identity_tags((1, 2, 3))
    rng = Random(553)
    disconnected = ((1, -1), (3, -3))
    patterns = closure((((1, -1, 1, -1), ()), disconnected, ((1, 2, -2, -1), (3, -3))))
    partitions = [dict(enumerate(values, 1)) for values in ((1, 2, 3), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 1, 1))]
    first, second = partitions[1], partitions[3]
    witness = (1, -3)
    separated = restricted_join(first, second, (1, 3))
    assert substitute(witness, partition_reading(disconnected, presentation, separated))
    assert not substitute(witness, partition_reading(disconnected, presentation, partitions[-1]))
    checks = Counter()
    for partition in (*partitions, None):
        kernels = {}
        for p in patterns:
            present = tuple(sorted({tag for tag, _ in pattern_alphabet(p, presentation)}))
            reading = partition if partition is not None else restricted_join(first, second, present)
            kernels[p] = Schreier(partition_reading(p, presentation, reading))
        for depth in (1, 2, 3):
            rows = random_rows(patterns, presentation, rng)
            perturbed = {}
            for p, kernel in kernels.items():
                delta = ()
                extra = [x for x, y in kernel.colors.items() if kernel.representatives[y] != x]
                if extra:
                    y = kernel.colors[extra[0]]
                    basis = [kernel.generator((anchor, x)) for anchor, x in zip(((), (y,), (-y,)), extra * 3)]
                    delta = basis[0]
                    for g in basis[1:depth]:
                        delta = commutator(delta, g)
                    assert delta and not congruent(delta, (), depth + 1, kernel)
                perturbed[p] = reduce_word(rows[p] + delta)
                assert congruent(rows[p], perturbed[p], depth, kernel)
            original, changed = retract(rows, presentation), retract(perturbed, presentation)
            for p, kernel in kernels.items():
                assert congruent(original[p], changed[p], depth, kernel)
                checks[depth] += 1
                if not congruent(original[p], changed[p], depth + 1, kernel):
                    checks["sharp", depth] += 1
    assert all(checks["sharp", depth] for depth in (1, 2, 3))
    print("relative lower-central congruences across five color partitions and their restricted-join example")
    for depth in (1, 2, 3):
        print(f"  gamma_{depth}: {checks[depth]} corrected rows, {checks['sharp', depth]} distinct at the next depth")
    print("the restricted join separates colors 1 and 3 on a row without color 2, even though the global join identifies them")

    # Approximate input face equations are enough for a simultaneous congruence
    # between the input and its retraction, at all of the required partitions.
    patterns = closure((((1, -1, 1, 1), (2, 3)), disconnected))
    base = retract(random_rows(patterns, presentation, rng), presentation)
    requirements = partitions[1:]
    depth = 3
    raw = {}
    for p in patterns:
        kernel = Schreier(partition_reading(p, presentation, partitions[0]))
        extra = [x for x, y in kernel.colors.items() if kernel.representatives[y] != x]
        delta = ()
        if extra:
            x = extra[0]
            y = kernel.colors[x]
            a, b, c = (kernel.generator((anchor, x)) for anchor in ((), (y,), (-y,)))
            delta = commutator(commutator(a, b), c)
        raw[p] = reduce_word(delta + base[p])
    assert compatibility_failures(raw, presentation)
    corrected = retract(raw, presentation)
    checks = 0
    for p in patterns:
        for reading in requirements:
            kernel = Schreier(partition_reading(p, presentation, reading))
            for face in faces(p):
                smaller, merge, include = face_maps(p, face, presentation)
                assert congruent(substitute(raw[p], merge), substitute(raw[smaller], include), depth, kernel)
            assert congruent(corrected[p], raw[p], depth, kernel)
            checks += 1
    print(f"inexact face equations corrected with {checks} simultaneous gamma_3 congruences on patterns allowing nonloops")


def permutation_read(word, values):
    value = (0, 1, 2)
    for x in word:
        letter = values[abs(x) - 1]
        value = compose(value, letter if x > 0 else invert_permutation(letter))
    return value


def compose(a, b):
    return tuple(a[i] for i in b)


def invert_permutation(value):
    return tuple(value.index(i) for i in range(len(value)))


def finite_readings():
    rng = Random(554)
    presentation = identity_tags((1, 2))
    patterns = closure((((1, -1, 1, -1), (2, -2)), ((1, 2, -2, -1), (2, -2))))
    rows = random_rows(patterns, presentation, rng)
    corrected = retract(rows, presentation)
    s3 = tuple(permutations(range(3)))
    assert compose(s3[1], s3[2]) != compose(s3[2], s3[1])

    @cache
    def finite_value(p, count, assignment):
        if not count:
            return permutation_read(rows[p], assignment)
        smaller, merge, include = face_maps(p, faces(p)[count - 1], presentation)
        mapped = tuple(assignment[merge[j] - 1] for j in range(1, len(merge) + 1))
        lifted = tuple(assignment[include[j] - 1] for j in range(1, len(include) + 1))
        desired = finite_value(smaller, len(faces(smaller)), lifted)
        correction = invert_permutation(finite_value(p, count - 1, mapped))
        return compose(desired, compose(correction, finite_value(p, count - 1, assignment)))

    count = 0
    for p in patterns:
        for _ in range(24):
            assignment = tuple(rng.choices(s3, k=length(p)))
            assert finite_value(p, len(faces(p)), assignment) == permutation_read(corrected[p], assignment)
            count += 1
    print(f"{count} exact readings in S3 agree with recursive evaluation using only finite-group operations")


def three_color_comparison():
    """Decide three finite-reading instances in the diagram of three-color-words.tex."""
    arrows = [{1: 1, **{x: 2 if x == i else 3 for x in (2, 3, 4)}} for i in (2, 3, 4)]
    return_swap = {1: 1, 2: 3, 3: 2}
    witness = (1,)
    assert all(substitute(witness, arrow) == (1,) for arrow in arrows)
    assert substitute((1,), return_swap) == (1,)
    assert permutation_read(witness, ((1, 0, 2),) * 4) == (1, 0, 2)

    # First three coordinates read the coefficient of a after each arrow.
    # The fourth reads total nonstar exponent. Compute the full image in C3^4.
    generators = [(0, 0, 0, 0)]
    generators.extend(tuple(int(arrow[x] == 2) for arrow in arrows) + (1,) for x in (2, 3, 4))
    image = {tuple(sum(n * g[j] for n, g in zip(counts, generators)) % 3 for j in range(4))
             for counts in product(range(3), repeat=4)}
    assert len(image) == 27
    assert {c[3] for c in image if c[:3] == (0, 0, 0)} == {0}
    print("three-color exact comparison with a return swap and an S3 reading")
    print("  nonstar count 0 mod 3 has witness star; counts 1 and 2 are obstructed by the 27-point C3^4 image")


if __name__ == "__main__":
    overlap_and_order()
    exhaustive_patterns_and_tags()
    color_transport_and_actual_maps()
    relative_congruences()
    finite_readings()
    three_color_comparison()
