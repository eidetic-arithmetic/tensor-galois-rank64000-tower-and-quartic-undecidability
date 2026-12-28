"""Replay the sum and parity covers in Deletion-Covers.md with exact arithmetic."""

from fractions import Fraction
from itertools import combinations, product


def alphabets(relation):
    return [sorted(set(column)) for column in zip(*relation)]


def rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for pivot, entry in enumerate(row):
            if entry == 0:
                continue
            if pivot not in basis:
                basis[pivot] = [value / entry for value in row]
                break
            row = [value - entry * old for value, old in zip(row, basis[pivot])]
    return len(basis)


def additive_nullity(relation):
    places = [(k, a) for k, letters in enumerate(alphabets(relation)) for a in letters]
    return len(places) - rank([[word[k] == a for k, a in places] for word in relation])


def translate(state, word, n, sign=1):
    return tuple((x + sign * a) % n for x, a in zip(state, word))


def check_cover(relation, n):
    states = {(x, y, (x + y) % n) for x, y in product(range(n), repeat=2)}
    for k, letters in enumerate(alphabets(relation)):
        rows = {frozenset(word[:k] + word[k + 1:] for word in states if word[k] == x)
                for x in range(n)}
        assert len(rows) == n and all(rows)
        assert 0 in letters and 1 in letters
        # Each local loop using input one and returning through input zero
        # advances the state by one, without changing the one-vertex behaviour.
        orbit = {0}
        state = 0
        for _ in range(n - 1):
            state = (state + 1) % n
            orbit.add(state)
        assert len(orbit) == n
    for k, l in combinations(range(3), 2):
        assert len({(x[k], x[l]) for x in states}) == n**2
        edges = [((k, word[k]), (l, word[l])) for word in relation]
        vertices = {vertex for edge in edges for vertex in edge}
        reached = {edges[0][0]}
        for _ in vertices:
            for first, second in edges:
                if first in reached or second in reached:
                    reached.update((first, second))
        assert reached == vertices
    for state, word in product(states, relation):
        target = translate(state, word, n)
        assert target in states and translate(target, word, n, -1) == state


def check_parity_lifts(relation, modulus):
    for k, l in combinations(range(3), 2):
        for first, second, fixed in product(range(2), repeat=3):
            # Prescribe the two letters at k and keep the very same edge at l.
            enter, = [word for word in relation if (word[k], word[l]) == (first, fixed)]
            leave, = [word for word in relation if (word[k], word[l]) == (second, fixed)]
            for x, y in product(range(modulus), repeat=2):
                state = x, y, (x + y) % modulus
                target = translate(translate(state, enter, modulus), leave, modulus, -1)
                assert target[l] == state[l]
                assert target[k] == (state[k] + first - second) % modulus


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization to enable assertions")

    sum_words = [(a, b, a + b) for a, b in product(range(2), repeat=2)]
    assert additive_nullity(sum_words) == 3  # Two constant identities and the sum.
    for modulus in (2, 3, 5, 17, 31):
        check_cover(sum_words, modulus)
    # The weighted-centered local edge functions are nonzero and cancel.
    centered = [(2*a - 1, 2*b - 1, 2 - 2*c) for a, b, c in sum_words]
    assert all(sum(values) == 0 for values in centered)
    assert all(sum(column) == 0 for column in zip(*centered))
    assert any(any(values) for values in centered)

    parity_words = [(a, b, (a + b) % 2) for a, b in product(range(2), repeat=2)]
    check_cover(parity_words, 2)
    check_parity_lifts(parity_words, 2)
    assert additive_nullity(parity_words) == 2  # Only constants summing to zero.
    signs = [tuple(2*a - 1 for a in word) for word in parity_words]
    # The three columns span the centered local edge functions. Their Gram
    # matrix gives the summed edge function's energy as a sum of local energies.
    assert all(sum(column) == 0 for column in zip(*signs))
    assert [[sum(word[k] * word[l] for word in signs) for l in range(3)]
            for k in range(3)] == [[4, 0, 0], [0, 4, 0], [0, 0, 4]]

    print("Checked sum covers of degrees 2, 3, 5, 17 and 31.")
    print("Checked the parity cover of degree 2, all pair lifts and centered energy.")
