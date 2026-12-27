"""Exact examples from the signed-section and diagonal-translation arguments."""

from itertools import permutations, product

from signed_profiles import Expanded, RootSystem, expand, four_cycle, margins, matrix_margins


def system(orders, support, phase, active, m=2):
    fibers = {(s, i, x): (0,) if i in active[s] else (0, m // 2)
              for s, row in enumerate(orders) for i, n in enumerate(row) for x in range(n)}
    out = RootSystem(orders, support, phase, fibers, m)
    assert out.active() == active
    return out


def shifts(s):
    for left, right in product(*(product(*(range(n) for n in side)) for side in s.orders)):
        yield left, right


def letters(s, side):
    return [(i, x, d) for i, n in enumerate(s.orders[side]) for x in range(n)
            for d in range(len(s.fibers[side, i, x]))]


def entry(s, a, b):
    i, x, d = a
    j, y, e = b
    if (i, j) not in s.support:
        return 0
    return s.root[(s.phase(i, j, x, y) + s.fibers[0, i, x][d]
                   + s.fibers[1, j, y][e]) % s.m][0]


def connected_letters(s):
    l, r = letters(s, 0), letters(s, 1)
    adj = {(0, a): {(1, b) for b in r if entry(s, a, b)} for a in l}
    adj.update({(1, b): {(0, a) for a in l if entry(s, a, b)} for b in r})
    seen = {(0, l[0])}
    queue = list(seen)
    for x in queue:
        for y in adj[x] - seen:
            seen.add(y)
            queue.append(y)
    return len(seen) == len(adj)


SUPPORT = {(i, j) for i, j in product(range(3), repeat=2) if i != j}
D = (0, 0, 1)
NAIVE = dict.fromkeys(SUPPORT, 0) | {(2, 1): 1, (0, 1): -1, (0, 2): 1}
NEUTRAL = dict.fromkeys(SUPPORT, 0) | {(2, 0): 1, (1, 0): -1, (1, 2): 1}


def cycle(subdual):
    def phase(i, j, x, y):
        return x * int((i, j) == (0, 1)) + y * int((i, j) == (1, 0))

    s = system(((2, 1, 1), (2 if subdual else 1, 1, 1)), SUPPORT, phase, ({2}, {2}))
    assert connected_letters(s)
    assert not any((i, j) in SUPPORT for i, j in product(*s.active()))
    assert matrix_margins(margins(SUPPORT, D, D), (3, 3)) == (D, D)
    hs = list(shifts(s))
    assert all(s.gauge(h) is not None for h in hs)
    # All integer tables follow this formula by eliminating leaves after
    # removing (0,1), which is the single nontree edge.
    assert len(SUPPORT) == 6
    margins(SUPPORT - {(0, 1)}, D, D)
    values = {}
    for j in range(-2, 3):
        table = {p: NEUTRAL[p] + j * (NAIVE[p] - NEUTRAL[p]) for p in SUPPORT}
        assert matrix_margins(table, (3, 3)) == (D, D)
        exact = expand(table, D, D, *s.active())
        theta = tuple(s.theta(D, D, table, h) for h in hs)
        assert all(s.ratios(exact, s.repeat(exact, h)) == {t} for h, t in zip(hs, theta))
        values[j] = theta
    assert set(values.values()) == ({(0, 1), (0, 0)} if not subdual
                                   else {(0, 0, 1, 1), (0, 1, 0, 1)})
    if not subdual:
        assert values[1] == (0, 1) and values[0] == (0, 0)
        # Distinct opposite degrees force every right class to be preserved.
        l, r = letters(s, 0), letters(s, 1)
        degrees = [{sum(entry(s, a, b) != 0 for a in l) for b in r if b[0] == j}
                   for j in range(3)]
        assert degrees == [{3}, {5}, {6}]
        # Once right classes stay fixed, left neighborhoods distinguish classes.
        left_neighborhoods = {i: frozenset(j for ii, j in SUPPORT if ii == i) for i in range(3)}
        assert len(set(left_neighborhoods.values())) == 3
        # Independent exhaustion of all support-preserving permutations.
        blocks = [list(permutations(a for a in letters(s, side) if a[0] == i))
                  for side, i in product((0, 1), range(3))]
        for choice in product(*blocks):
            target_l = sum(choice[:3], ())
            target_r = sum(choice[3:], ())
            assert any(entry(s, aa, bb) != -entry(s, a, b)
                       for (a, aa), (b, bb) in product(zip(l, target_l), zip(r, target_r)))
        print("A connected six-cycle has one active class on each side and no supported active pair.")
        print("Signed tables give both characters. The naive path has sign and the other path kills it.")
        print("Exhaustion of the support permutations confirms that the matrix is distinct from its negative.")
        return
    h = ((1, 0, 0), (1, 0, 0))
    assert all(theta[hs.index(h)] == 1 for theta in values.values())
    def move(side, point):
        i, x, d = point
        return i, s.translate(side, i, x, h), d ^ int(i != 2)

    l, r = letters(s, 0), letters(s, 1)
    assert {move(0, a) for a in l} == set(l)
    assert {move(1, b) for b in r} == set(r)
    assert all(entry(s, move(0, a), move(1, b)) == -entry(s, a, b) for a, b in product(l, r))
    print("Adding a second coordinate gives two nontrivial characters with a common sign on one shift.")
    print("The actual unexpanded matrix admits a signed deletion by two permutations.")


def hidden_branch():
    support = {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}
    s = system(((2, 1, 1), (1, 2, 1)), support,
               lambda i, j, x, y: x*y*int((i, j) == (0, 1)), ({2}, {1}))
    assert connected_letters(s)
    d = (0, 1, 0)
    t = margins(support, D, d)
    assert t[0, 1] == 0 and matrix_margins(t, (3, 3)) == (D, d)
    h = ((1, 0, 0), (0, 0, 0))
    assert s.gauge(h) is None
    plain = Expanded(((0, 1, 2), (0, 1, 2)), (D, d), t)
    assert s.ratios(plain, h) == {0}
    c = expand(t, D, d, *s.active())
    a, b = (c.classes[0].index(i) for i in (0, 1))
    u = c.classes[1].index(1)
    hidden = dict.fromkeys(c.table, 0)
    col_two = c.classes[1].index(2)
    hidden[b, col_two] = -1
    for k, (old, weight) in enumerate(zip(c.classes[0], c.signs[0])):
        if old == 2:
            hidden[k, col_two] = weight
    for k, (old, weight) in enumerate(zip(c.classes[1], c.signs[1])):
        if old == 1:
            hidden[b, k] = weight
    varied = four_cycle(hidden, a, b, u, u+1)
    assert c.projected(hidden) == t
    assert matrix_margins(hidden, tuple(map(len, c.signs))) == c.signs
    assert c.projected(varied) == t
    assert matrix_margins(varied, tuple(map(len, c.signs))) == c.signs
    assert s.ratios(c, s.repeat(c, h), hidden) == {0}
    assert s.ratios(c, s.repeat(c, h), varied) == {0, 1}
    print("An inactive tree branch hides an incoherent shift in the sole unexpanded table.")
    print("A four-copy variation preserves both margins and detects the shift.")


def diagonal():
    s = system(((2,), (2,)), {(0, 0)}, lambda i, j, x, y: x+y+2*x*y, ({0}, {0}), 4)
    signs = (1, 1, -1, 0, 0)
    table = dict.fromkeys(product(range(5), repeat=2), 0)
    table.update({(0, 0): 1, (1, 2): 1, (2, 1): 1, (2, 2): -2})
    c = Expanded(((0,)*5, (0,)*5), (signs, signs), table)
    assert c.projected() == {(0, 0): 1}
    assert matrix_margins(table, (5, 5)) == c.signs
    assert s.root_sum(s.phase(0, 0, x, y) for x, y in product(range(2), repeat=2)) == (2, 2)
    diagonal_ratios = [s.ratios(c, s.repeat(c, h)) for h in shifts(s)]
    assert diagonal_ratios == [{0}, {1, 3}, {1, 3}, {0}]
    off = ((0, 1, 0, 0, 0), (0, 0, 1, 0, 0))
    assert s.ratios(c, off) == {2}
    zero = ((0,)*5, (0,)*5)
    for u in s.points(c):
        pi = tuple(sum(a*b for a, b in zip(signs, row)) % 2 for row in u)
        for w in shifts(s):
            v = s.repeat(c, w)
            mixed = (s.amplitude(c, u) + s.amplitude(c, v)
                     - s.amplitude(c, s.shift(c, u, v)) - s.amplitude(c, zero))
            x, y = pi
            z, t = w[0][0], w[1][0]
            base = s.phase(0, 0, x, y) + s.phase(0, 0, z, t) - s.phase(0, 0, x^z, y^t)
            assert (mixed-base) % 4 == 0
    print("The live one-class phase has sum 2+2i. Its repeated diagonal shifts have no scalar sign.")
    print("An off-diagonal two-copy shift acts by minus one. All 4096 mixed pairings project exactly.")


if __name__ == "__main__":
    cycle(False)
    cycle(True)
    hidden_branch()
    diagonal()
