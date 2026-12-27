from itertools import combinations, permutations, product
from math import gcd

from support_words import (
    FiniteGroup,
    SupportEdge,
    SupportSystem,
    WordLevel,
    component_image,
    order_two_lists,
    word_image,
)


def odd_mod_two():
    return WordLevel.universal_abelian(2)


def split_system(alphabets, edges):
    supplied = {(e.i, e.j, e.character) for e in edges}
    complete = list(edges)
    for i, j in combinations(range(5), 2):
        rectangle = tuple(product(alphabets[i], alphabets[j]))
        for character, maker in ((0, SupportEdge.trivial), (1, SupportEdge.order_two)):
            if (i, j, character) not in supplied:
                complete.append(maker(i, j, rectangle))
    return SupportSystem(alphabets, complete)


def check_fourier(system, contexts):
    """Independently extract the order-two tables of the same whole lists."""
    system.validate_auxiliary_supports()
    tables = {
        (e.i, e.j, e.subgroup, e.character): set(e.relation)
        for e in system.edges
    }
    for (i, j, subgroup, character), support in tables.items():
        left, right = (system.fixed_letters(a, subgroup) for a in (i, j))
        context = contexts[i, j]
        extracted = {
            (a, b): sum((-1) ** (character * x) for x in context[a, b])
            for a, b in product(left, right)
        }
        assert all(v in (0, 2) for v in extracted.values())
        assert {pair for pair, value in extracted.items() if value} == support
    for _, lists in contexts.items():
        assert all(len(pair) == 2 and pair[0] == 0 and pair[1] in (0, 1)
                   for pair in lists.values())


def check_matrix_equations(witness, contexts):
    """Use the actual Fourier coefficients and both indexed matrices."""
    for edge, (even, odd) in zip(witness.test.system.edges, witness.indicators):
        i, j = edge.i, edge.j
        system = witness.test.system
        reps = [system.maps[g] for g in edge.subgroup]
        fixed_letters = [system.fixed_letters(k, edge.subgroup) for k in (i, j)]
        fixed_states = [
            witness.test.spaces[k].fixed(tuple(action[k] for action in reps), odd=False)
            for k in (i, j)
        ]
        for a, b in product(*fixed_letters):
            coefficient = sum((-1) ** (edge.character * color)
                              for color in contexts[i, j][a, b])
            for x, y in product(*fixed_states):
                _, after_x = witness.compare(i, a, x)
                _, after_y = witness.compare(j, b, y)
                assert coefficient * ((x, y) in even) == coefficient * ((after_x, after_y) in odd)


def split_fourier(system):
    supports = {(e.i, e.j): e.relation for e in system.edges if e.character == 1}
    contexts = {
        (i, j): order_two_lists(
            system.alphabets[i], system.alphabets[j],
            supports.get((i, j), tuple(product(system.alphabets[i], system.alphabets[j]))),
        )
        for i, j in combinations(range(5), 2)
    }
    check_fourier(system, contexts)
    return contexts


def direct_pair_image(level, left, right, relation, *, odd):
    source = level.words(relation)
    return {
        (source.project(state, left, {p: p[0] for p in relation}, odd=odd),
         source.project(state, right, {p: p[1] for p in relation}, odd=odd))
        for state in source.representatives
    }


def exhaustive_relations():
    left_alpha, right_alpha = tuple(range(2)), tuple(range(3))
    rectangle = tuple(product(left_alpha, right_alpha))
    level = odd_mod_two()
    left, right = (level.words(a) for a in (left_alpha, right_alpha))
    for bits in range(1 << len(rectangle)):
        relation = tuple(p for i, p in enumerate(rectangle) if bits & (1 << i))
        images = word_image(left, right, relation)
        for odd, image in enumerate(images):
            assert image == component_image(level, left, right, relation, odd=bool(odd))
            if relation:
                assert image == direct_pair_image(level, left, right, relation, odd=bool(odd))
    print("all 64 supports in a 2-by-3 table: direct quotient, pair generation and components agree")


def disconnected():
    alphabets = (tuple(range(4)), tuple(range(5)), (0,), (0,), (0,))
    relation = ((0, 0), (1, 0), (2, 1), (2, 2), (3, 2), (3, 3))
    constraints = (SupportEdge.order_two(0, 1, relation),
                   SupportEdge.order_two(0, 2, ((0, 0),)),
                   SupportEdge.order_two(1, 3, ((1, 0),)))
    system = split_system(alphabets, constraints)
    lists = split_fourier(system)
    level = odd_mod_two()
    test = system.check(level)
    left, right = test.spaces[:2]
    allowed = test.images[0][1]
    assert (left.evaluate((0, 2, 1)), right.evaluate((0, 2, 0))) in allowed
    assert all(y != right.evaluate((4,)) for _, y in allowed)
    assert allowed == component_image(level, left, right, relation, odd=True)
    for skipped in range(3):
        smaller = split_system(alphabets, constraints[:skipped] + constraints[skipped + 1:])
        assert smaller.check(level).solution() is not None
    witness = test.witness()
    assert witness.verify() == (1, 0)
    check_matrix_equations(witness, lists)
    assert witness.edge_repetitions[:3] == (2, 2, 2)
    assert sorted(witness.edge_repetitions) == [1] * 10 + [2] * 10
    for left_color, right_color in product(range(2), repeat=2):
        assert (left_color - right_color) * witness.edge_repetitions[0] % 2 == 0
    assert [len(states) for states in witness.state_sets] == [8, 16, 1, 1, 1]
    print("disconnected nonmatching support: an ordinary lift, an isolated letter, and matrix sums 1 vs 0")
    print("  state sizes 8,16,1,1,1; each order-two occurrence doubled for vertex flow")


def bridge_letters():
    alphabets = ((0, 1, 2), (0, 1), (0,), (0,), (0,))
    relation = ((0, 0), (1, 0), (1, 1), (2, 1))
    system = split_system(alphabets, (
        SupportEdge.order_two(0, 1, relation),
        SupportEdge.order_two(0, 2, ((0, 0),)),
        SupportEdge.order_two(1, 3, ((1, 0),)),
    ))
    split_fourier(system)
    test = system.check(odd_mod_two())
    lift = ((0, 0), (1, 0), (1, 1))
    target = (test.spaces[0].evaluate((0,)), test.spaces[1].evaluate((1,)))
    assert all(pair in relation for pair in lift)
    assert tuple(test.spaces[i].evaluate(tuple(pair[i] for pair in lift))
                 for i in range(2)) == target
    assert test.solution()[:2] == target
    assert not {(a, b) for a, b in relation if a == 0 and b == 1}
    print("bridge letters: the original components admit a pinned pair deleted by premature trimming")


def permutation_cycles():
    for order in (2, 3):
        letters = tuple(range(order))
        identity = tuple((a, a) for a in letters)
        cyclic = tuple((a, (a + 1) % order) for a in letters)
        system = split_system((letters,) * 3 + ((0,), (0,)), (
            SupportEdge.order_two(0, 1, identity),
            SupportEdge.order_two(1, 2, identity),
            SupportEdge.order_two(0, 2, cyclic),
        ))
        split_fourier(system)
        for n in range(1, order + 1):
            exponent = {1: 1, 2: 2, 3: 6}[n]
            test = system.check(WordLevel.universal_abelian(n))
            assert sum(1 for _ in test.assignments()) == (gcd(order, exponent) == 1)
            if gcd(order, exponent) != 1:
                assert test.witness().verify() == (gcd(order, exponent), 0)
        print(f"{order}-cycle: first fails at E_{order}/O_{order}, even sums {order} vs 0")


def k4():
    letters = (1, 2, 3)
    alphabets = (letters,) * 4 + ((0,),)
    unequal = tuple((a, b) for a, b in product(letters, repeat=2) if a != b)
    system = split_system(alphabets, tuple(
        SupportEdge.order_two(i, j, unequal) for i, j in combinations(range(4), 2)
    ))
    split_fourier(system)
    assert not any(
        all(a != b for a, b in combinations(colors, 2)) for colors in product(letters, repeat=4)
    )
    # The middle letter cancels a different neighbor at each endpoint.
    ordinary_lift = ((1, 2), (3, 2), (3, 1))
    assert all(pair in unequal for pair in ordinary_lift)
    left, right = (tuple(pair[col] for pair in ordinary_lift) for col in range(2))
    assert left == (1, 3, 3) and right == (2, 2, 1)
    test = system.check(odd_mod_two())
    for i in range(4):
        assert test.spaces[i].evaluate(left) == test.spaces[i].evaluate(right)
    assert test.solution() is not None
    print("K4 inequality: no one-letter solution, explicit alternating odd lifts project to [1] at all four sites")


def quadratic_galois():
    first = (0, 1, 2, 3)
    alphabets = (first,) + ((0,),) * 4
    actions = (alphabets, ((0, 2, 1, 3),) + alphabets[1:])
    allowed = {(0, 1): {0, 1, 2}, (0, 2): {1, 2, 3}}
    trivial, whole = frozenset({0}), frozenset({0, 1})
    r0 = [SupportEdge.order_two(i, j, ((a, 0) for a in sorted(s)))
          for (i, j), s in allowed.items()]
    level = odd_mod_two()
    assert SupportSystem(alphabets, r0).check(level).solution() is not None
    assert SupportSystem(alphabets, r0, actions).check(level).solution() is None

    # Realize all tables: L = Q(sqrt(-1)); a rational Brauer color of
    # invariant 1/2 at 5 and 13 retains order two after restriction to L.
    assert all(any(x * x % p == p - 1 for x in range(p)) for p in (5, 13))
    contexts = {}
    complete = []
    for i, j in combinations(range(5), 2):
        rectangle = tuple(product(alphabets[i], alphabets[j]))
        support = {(a, b) for a, b in rectangle if (i, j) not in allowed or a in allowed[i, j]}
        contexts[i, j] = order_two_lists(alphabets[i], alphabets[j], support)
        for group in (trivial, whole):
            fixed = tuple(
                (a, b) for a, b in rectangle
                if group == trivial or ((i != 0 or a in (0, 3)) and (j != 0 or b in (0, 3)))
            )
            restricted = tuple(pair for pair in fixed if pair in support)
            assert restricted
            complete.append(SupportEdge.trivial(i, j, fixed, subgroup=group))
            complete.append(SupportEdge.order_two(i, j, restricted, subgroup=group))

    system = SupportSystem(alphabets, complete, actions)
    check_fourier(system, contexts)
    assert all(system.fixed_letters(i, whole) for i in range(5))
    for (i, j), lists in contexts.items():
        assert all(lists[system.maps[1][i][a], system.maps[1][j][b]] == colors
                   for (a, b), colors in lists.items())
    test = system.check(level)
    witness = test.witness()
    assert witness.verify() == (1, 0)
    check_matrix_equations(witness, contexts)
    untransported = SupportEdge.order_two(0, 1, ((1, 0),), subgroup=whole)
    try:
        SupportSystem(alphabets, (untransported,), actions)
    except ValueError as error:
        assert "subgroup-fixed" in str(error)
    else:
        raise AssertionError("nonfixed edge letter was accepted")
    print("quadratic action: split constraints admit [1]; no fixed odd lift for their common swapped letters")
    print("  complete Q(i) fixed-set Fourier tables and auxiliary inclusions give matrix sums 1 vs 0")


def symmetric_group():
    elements = tuple(permutations(range(3)))
    indices = {g: i for i, g in enumerate(elements)}
    return FiniteGroup(tuple(
        tuple(indices[tuple(g[h[a]] for a in range(3))] for h in elements)
        for g in elements
    ))


def noncommuting():
    s3 = symmetric_group()
    level = WordLevel(groups=(s3,))
    letters = (0, 1, 2)
    space = level.words(letters)
    u = space.evaluate((1, 0, 2, 0))
    v = space.evaluate((2, 0, 1, 0))
    assert u != v
    relation = ((0, 0), (1, 0), (2, 1), (2, 2))
    even, odd = word_image(space, space, relation)
    assert len(even) == len(odd)
    assert even == component_image(level, space, space, relation, odd=False)
    assert odd == component_image(level, space, space, relation, odd=True)
    # The first component may be changed freely on the left, the second
    # freely on the right, but transporting a component cannot be bypassed.
    assert (space.evaluate((1,)), space.evaluate((0,))) in odd
    assert (space.evaluate((1,)), space.evaluate((1,))) not in odd
    print(f"S3 word quotient: {len(space.representatives)} even states on three letters; "
          f"{len(odd)} odd lift pairs in the disconnected relation")


if __name__ == "__main__":
    exhaustive_relations()
    disconnected()
    bridge_letters()
    permutation_cycles()
    k4()
    quadratic_galois()
    noncommuting()
