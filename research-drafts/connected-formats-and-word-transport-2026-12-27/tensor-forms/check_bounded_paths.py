"""Independent finite readings, transport, and relative-depth replays."""

from collections import Counter
from itertools import product
from random import Random

from bounded_paths import BoundedPaths, ColorPoint, FlowState, evaluate_colors
from loop_replays import Schreier, commutator, congruent
from marginal_replays import inverse, substitute
from word_marginals import reduce_word


def matrix_reading(word, assigned):
    """Evaluate independently in upper-unitriangular three-by-three matrices."""
    a, b, c = 0, 0, 0
    for letter in word:
        x, y, z = assigned[abs(letter)]
        if letter < 0:
            x, y, z = -x, -y, x * y - z
        a, b, c = (a + x) % 3, (b + y) % 3, (c + z + a * y) % 3
    return a, b, c


def vertices(word, colors):
    vertex = ()
    yield vertex
    for signed in word:
        y = colors[abs(signed)]
        vertex = reduce_word((*vertex, y if signed > 0 else -y))
        yield vertex


def signed_flow(word, modulus):
    """Tally the oriented edges from the entire projected path at once."""
    points = [evaluate_colors(word[:j]) for j in range(len(word) + 1)]
    tally = Counter((points[i], x) for i, x in enumerate(word) if x > 0)
    tally.subtract((points[i + 1], -x) for i, x in enumerate(word) if x < 0)
    return FlowState(points[-1], tuple(sorted((q, y, c % modulus) for (q, y), c in tally.items() if c % modulus)))


def slow_terminal(word, colors, operation):
    """Recover each terminal register by scanning its coset indicator afresh."""
    projected = tuple(colors[abs(x)] if x > 0 else -colors[abs(x)] for x in word)
    state = operation.color_state(projected)
    points = [evaluate_colors(projected[:j]) for j in range(len(word) + 1)]
    backward = state.endpoint.inverse()
    registers = {}
    for y in state.endpoint.support():
        membership = [y not in (backward * q).support() for q in points]
        assert not membership[0] and membership[-1]
        registers[y] = tuple(abs(x) * (after - before) for x, before, after in zip(word, membership, membership[1:])
                             if after != before)
    return reduce_word(letter for y in operation.representative(state) for letter in (
        registers[y] if y > 0 else inverse(registers[-y])
    ))


def parity_and_flow():
    op = BoundedPaths((1, 2))
    exchange = {1: 2, 2: 1}
    word = (-1, 2, -1)
    state = op.color_state(word)
    assert op.modulus == 2
    assert state.endpoint == state.endpoint.rename(exchange)
    assert state.endpoint.support() == {1, 2}
    assert state != state.rename(exchange)
    assert op.representative(state.rename(exchange)) == substitute(op.representative(state), exchange)

    checked = bad_endpoints = 0
    for length in range(6):
        for word in product((-2, -1, 1, 2), repeat=length):
            state = op.color_state(word)
            assert state == signed_flow(word, op.modulus)
            assert state == op.color_state(reduce_word(word))
            assert op.color_state(word + inverse(word)) == FlowState()
            changed = op.color_state(substitute(word, exchange))
            assert changed == state.rename(exchange)
            representative = op.representative(state)
            assert evaluate_colors(representative) == state.endpoint
            assert op.representative(changed) == substitute(representative, exchange)
            assert set(map(abs, representative)) == state.endpoint.support()
            if state.endpoint == changed.endpoint and state.endpoint.support():
                assert state != changed
                bad_endpoints += 1
            checked += 1
    print(f"{checked} signed-flow replays are equivariant, including {bad_endpoints} exchange-fixed endpoints separated by parity")

    op = BoundedPaths((1, 2, 3))
    cycle = {1: 2, 2: 3, 3: 1}
    point = ColorPoint(((1, 1), (2, 1), (3, 1)))
    word = point.representative()
    colors = {a: a for a in cycle}
    assert op.modulus == 6 and point.rename(cycle) == point
    assert op.color_state(word).rename(cycle) != op.color_state(word)
    assert op.take(substitute(word, cycle), colors) == substitute(op.take(word, colors), cycle)
    print("the combined flow also separates a three-cycle-fixed endpoint on three essential colors")


def retained_tests():
    op = BoundedPaths((1, 2))
    words = ((1, 2, 1), (-1, 2, -1), (1, 2, -1, -2),
             (1, 1, 1, 2, 1, -2, -1), (2, -1, 2, -1, -2, 1))
    colors = {1: 1, 2: 2}
    letters = tuple(product(range(3), repeat=3))
    assert matrix_reading((1, 2), {1: (1, 0, 0), 2: (0, 1, 0)}) != matrix_reading(
        (2, 1), {1: (1, 0, 0), 2: (0, 1, 0)}
    )
    count = changed = 0
    for word in words:
        output = op.take(word, colors)
        changed += output != reduce_word(word)
        for first, second in product(letters, repeat=2):
            assigned = {1: first, 2: second}
            assert matrix_reading(output, assigned) == matrix_reading(word, assigned)
            count += 1
    assert changed

    rng = Random(3742)
    colors = {1: 1, 2: 1, 3: 2, 4: 2}
    samples = loop_count = 0
    reached = 0
    for length in range(1, 13):
        for _ in range(13):
            word = tuple(rng.choice((-4, -3, -2, -1, 1, 2, 3, 4)) for _ in range(length))
            replay = op.replay(word, colors)
            assert replay.terminal == slow_terminal(word, colors, op)
            assert len(replay.loops) == length
            for i, loop in enumerate(replay.loops):
                assert not substitute(loop, colors)
                reached = max(reached, max(map(len, vertices(loop, colors))))
                if i + 1 < len(word) and word[i + 1] == -word[i]:
                    assert replay.loops[i + 1] == inverse(loop)
                loop_count += 1
            reached = max(reached, max(map(len, vertices(replay.terminal, colors))))
            assert substitute(replay.word, colors) == op.representative(replay.state)
            assert replay.word == op.take(reduce_word(word), colors)
            assigned = {x: rng.choice(letters) for x in colors}
            assert matrix_reading(replay.word, assigned) == matrix_reading(word, assigned)
            samples += 1
    assert reached <= op.radius_bound
    long_word = (1, 3) * 40
    assert max(map(len, vertices(long_word, colors))) == 80
    assert max(map(len, vertices(op.take(long_word, colors), colors))) <= op.radius_bound
    assert op.take((1, 1, 1), colors) == () and op.take((1,), colors) == (1,)
    print(f"{count} exhaustive and {samples} seeded finite matrix readings are retained")
    print(f"{loop_count} emissions are coarse loops, reaching radius {reached} within bound {op.radius_bound}")


def fixed_paths_and_maps():
    tree = ((1, 2), (1, -2), (-1, 2), (-1, -2))
    source = BoundedPaths((1, 2), tree, modulus=6)
    colors = {1: 1, 2: 1, 3: 2, 4: 2}
    actual_map = {1: 11, 2: 11, 3: 12, 4: 13}
    swapped = {1: 2, 2: 1}
    embedding = {1: 9, 2: 4}
    target = BoundedPaths((4, 6, 9), [substitute(v, embedding) for v in tree], modulus=6)
    fixed_color_vertices = {(), (1,), (-1,), (2,), (-2,)} | set(tree) | {substitute(v, swapped) for v in tree}
    collapsed = {actual_map[x]: y for x, y in colors.items()}
    transported = {actual_map[x]: embedding[y] for x, y in colors.items()}
    exchanged = {actual_map[x]: swapped[y] for x, y in colors.items()}
    checked = fixed = fixed_nonloops = new_backtracks = 0
    for length in range(4):
        for word in product((-4, -3, -2, -1, 1, 2, 3, 4), repeat=length):
            result = source.replay(word, colors)
            if all(v in fixed_color_vertices for v in vertices(word, colors)):
                assert result.word == reduce_word(word)
                fixed += 1
                fixed_nonloops += bool(substitute(word, colors))
            mapped = substitute(word, actual_map)
            new_backtracks += len(mapped) < len(reduce_word(word))
            assert source.take(mapped, collapsed) == substitute(result.word, actual_map)
            assert source.take(mapped, exchanged) == substitute(result.word, actual_map)
            image = target.replay(mapped, transported)
            assert image.word == substitute(result.word, actual_map)
            assert image.state == result.state.rename(embedding)
            checked += 1
    assert new_backtracks and fixed_nonloops
    try:
        BoundedPaths((1, 2), ((1, 1), (-1,)))
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a prescribed tree that the quotient cannot separate")
    print(f"{fixed} specified-tree paths are fixed, including {fixed_nonloops} nonloops")
    print(f"{checked} compatible map checks each for collapse, exchange and injection, creating {new_backtracks} new backtracks")


def relative_depths():
    colors = {1: 1, 2: 1, 3: 1, 4: 2, 5: 2, 6: 2}
    finer = {1: 1, 2: 1, 3: 2, 4: 3, 5: 3, 6: 4}
    fine_to_coarse = {1: 1, 2: 1, 3: 2, 4: 2}
    ker = Schreier(finer)
    operation = BoundedPaths((1, 2))
    generators = tuple(ker.generator((anchor, x)) for anchor in ((), (2,), (3,), (-4,)) for x in (2, 5))
    rng = Random(4242)
    for depth in (1, 2, 3, 4):
        effective = 0
        samples = 8 if depth < 4 else 2
        for j in range(samples):
            letters = rng.sample(generators, depth)
            delta = letters[-1]
            for g in reversed(letters[:-1]):
                delta = commutator(g, delta)
            base = (3, -5, 1) if j % 2 else (-6, 3, 4, 2)
            raw = reduce_word(delta + base if j % 3 else base + delta)
            assert substitute(raw, finer) == substitute(base, finer)
            assert substitute(raw, colors)
            assert congruent(raw, base, depth, ker) and not congruent(raw, base, depth + 1, ker)
            left, right = operation.take(raw, colors), operation.take(base, colors)
            assert congruent(left, right, depth, ker)
            assert substitute(left, finer) == operation.take(substitute(raw, finer), fine_to_coarse)
            effective += not congruent(left, right, depth + 1, ker)
        assert effective
        print(f"{samples} nonloop congruences at finer gamma_{depth} are preserved, {effective} still nontrivial at the next depth")


if __name__ == "__main__":
    parity_and_flow()
    retained_tests()
    fixed_paths_and_maps()
    relative_depths()
