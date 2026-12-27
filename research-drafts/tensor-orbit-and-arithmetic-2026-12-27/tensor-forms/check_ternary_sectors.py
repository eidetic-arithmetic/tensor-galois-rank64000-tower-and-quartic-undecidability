"""Finite split-field checks for the ternary sector span and marked links."""

from itertools import product
from math import lcm, prod

FIELD = 97
M = 4
EXPONENT = 2*M


def root(order):
    return next(x for x in range(1, FIELD)
                if pow(x, order, FIELD) == 1
                and all(pow(x, k, FIELD) != 1 for k in range(1, order)))


I = root(M)
LOCAL_ID = (0, 0, 0)
ID = (LOCAL_ID, LOCAL_ID)
FLIP = (1, 0, 0)
LAMP = (0, 1, 0)
A = (FLIP, LAMP)
B = (LAMP, FLIP)


def apply_local(g, state):
    letter, label = state
    return letter ^ g[0], (label+g[letter+1]) % M


def compose_local(g, h):
    """First travel by g, and then by h."""
    return (g[0] ^ h[0],
            *((g[a+1]+h[(a ^ g[0])+1]) % M for a in (0, 1)))


def compose(g, h):
    return tuple(compose_local(u, v) for u, v in zip(g, h))


def prefixes(word):
    out = [ID]
    for g in word:
        out.append(compose(out[-1], g))
    return out


def inverse(g):
    return prefixes((g,)*(EXPONENT-1))[-1]


def character(g):
    return pow(I, g[0][1]+g[0][2], FIELD)


def rank(rows, width):
    pivots = {}
    for row in rows:
        row = [x % FIELD for x in row]
        for j, old in sorted(pivots.items()):
            row = [(x-row[j]*y) % FIELD for x, y in zip(row, old)]
        j = next((j for j, x in enumerate(row) if x), None)
        if j is not None:
            pivots[j] = [x*pow(row[j], -1, FIELD) % FIELD for x in row]
            if len(pivots) == width:
                break
    return len(pivots)


def check_types():
    local = tuple(product(range(2), range(M), range(M)))
    for g, h in product(local, repeat=2):
        for point in product(range(2), range(M)):
            assert apply_local(compose_local(g, h), point) == apply_local(h, apply_local(g, point))
        assert character(compose((g, h), (h, g))) == character((g, h))*character((h, g)) % FIELD
    assert compose(A, B) != compose(B, A)
    assert compose(inverse(A), compose(A, B)) == B
    assert compose(compose(A, B), inverse(A)) != B
    for g in (A, B, compose(A, B)):
        assert compose(g, inverse(g)) == compose(inverse(g), g) == ID
    assert prefixes((compose(A, B),)*4)[-1] != ID
    assert prefixes((compose(A, B),)*EXPONENT)[-1] == ID
    print("Two independent type coordinates have genuine noncommutation and an element of order eight.")


def recurrence(word, eta):
    values = [1]
    for g in word:
        values.append(values[-1]*character(g)*pow(eta, -1, FIELD) % FIELD)
    return values


def close(word, eta):
    order = next(j for j in range(1, FIELD) if pow(eta, j, FIELD) == 1)
    return word*lcm(order, EXPONENT)


def aggregate(word, p, start, eta):
    """Replay the prefix replacements as products of independent sums."""
    gs = prefixes(word)
    assert gs[-1] == ID
    values = recurrence(word, eta)
    assert values[-1] == 1
    # These independent source sums are nonzero but deliberately unequal.
    source = [1+i % 11 for i in range(1, len(word))]
    original = prod(source) % FIELD
    out = [0]*p
    for t, g in enumerate(word):
        assert compose(inverse(gs[t]), gs[t+1]) == g
        # Replace the t-th independent X by Y at prefix type G_t.
        changed = original
        if t:
            target = source[t-1]*character(gs[t]) % FIELD
            changed = original*pow(source[t-1], -1, FIELD)*target % FIELD
        term = changed*pow(eta, -t, FIELD) % FIELD
        assert term == original*values[t] % FIELD
        out[(start+t) % p] += term
    assert original
    return tuple(x*pow(original, -1, FIELD) % FIELD for x in out)


def operator(vector, ratios, eta):
    p = len(vector)
    return tuple((vector[(j+1) % p]-r*pow(eta, -1, FIELD)*vector[j]) % FIELD
                 for j, r in enumerate(ratios))


def span_check(choices, eta):
    p = len(choices)
    variable = {j for j, row in enumerate(choices) if len(set(map(character, row))) > 1}
    base = [row[0] for row in choices]
    if variable and prod(map(character, base)) % FIELD == pow(eta, p, FIELD):
        j = min(variable)
        base[j] = next(g for g in choices[j] if character(g) != character(base[j]))
    ratios = tuple(map(character, base))
    predicted = len(variable) if variable else int(prod(ratios) % FIELD == pow(eta, p, FIELD))
    witnesses = []
    if variable:
        assert aggregate(close(tuple(base), eta), p, 0, eta) == (0,)*p
        for i in sorted(variable):
            start = (i+1) % p
            one = tuple(base[(start+t) % p] for t in range(p))
            alt = next(g for g in choices[i] if character(g) != character(one[-1]))
            two = one[:-1]+(alt,)
            a = recurrence(one, eta)[-1]
            b = recurrence(two, eta)[-1]
            # Use m and root orders to close both period multipliers.
            n = lcm(EXPONENT, next(j for j in range(1, FIELD) if pow(eta, j, FIELD) == 1))
            assert pow(a, n, FIELD) == pow(b, n, FIELD) == 1 and a != b
            row1 = one+two+one*(n-1)+two*(n-1)
            row2 = two+one+one*(n-1)+two*(n-1)
            s1 = sum(recurrence(row1, eta)[t] for t in range(0, len(row1), p)) % FIELD
            s2 = sum(recurrence(row2, eta)[t] for t in range(0, len(row2), p)) % FIELD
            assert (s1-s2) % FIELD == (a-b) % FIELD
            v1 = aggregate(row1*EXPONENT, p, start, eta)
            v2 = aggregate(row2*EXPONENT, p, start, eta)
            assert (v1[start]-v2[start]) % FIELD == EXPONENT*(a-b) % FIELD
            v = v1 if v1[start] else v2
            errors = operator(v, ratios, eta)
            assert {j for j, x in enumerate(errors) if x} == {i}
            witnesses.append(v)
        assert rank(witnesses, p) == predicted
    # Enumerate a short independent collection, retaining one period
    # for each scalar profile. One- and two-period base loops alone
    # may all cancel when the extra root has order three.
    periods = tuple({tuple(map(character, row)): row for row in product(*choices)}.values())
    oracle = [aggregate(close(sum(rows, ()), eta), p, 0, eta)
              for k in range(1, 4) for rows in product(periods, repeat=k)]
    assert all(not x for v in oracle for i, x in enumerate(operator(v, ratios, eta))
               if i not in variable)
    assert rank(oracle, p) == predicted
    noun = "position" if len(variable) == 1 else "positions"
    print(f"At visible period {p} the predicted and replayed dimensions are {predicted}, "
          f"with {len(variable)} variable {noun}.")


def check_spans():
    unrelated = (LOCAL_ID, FLIP)
    diagonal = ((0, 1, 1), LAMP)
    span_check(((ID, B),), 1)
    span_check(((ID, B), (A, unrelated), (A, diagonal), (B, compose(B, A))), root(3))
    fixed = ((B, compose(B, A)), (inverse(B),))
    span_check(fixed, 1)
    span_check(fixed, I)


def check_local_link():
    # A proper pair below a disconnected auxiliary ties two nonconflicts.
    # Construct the actual state graph before recovering the sectors.
    block = ((1, 3), (3, 1))
    period = (0, 1, 1, 0)
    p = len(period)
    states = tuple(product(range(p), range(3)))

    def advance(letter, state):
        t, label = state
        return letter ^ period[t], ((t+1) % p, (label+1-2*letter) % 3)

    def involution(state):
        t, label = state
        return t, -label % 3

    def linked(left, right):
        return left[0] == right[0]

    for a, state in product((0, 1), states):
        b, target = advance(a, state)
        assert advance(1-a, involution(state)) == (1-b, involution(target))
    for left, right, a, b in product(states, states, (0, 1), (0, 1)):
        c, x = advance(a, left)
        d, y = advance(b, right)
        assert linked(left, right) == linked(x, y)
        if linked(left, right):
            assert block[a][b] == block[c][d]
    reached = {(0, 0)}
    frontier = [(0, 0)]
    for state in frontier:
        for a in (0, 1):
            _, nxt = advance(a, state)
            if nxt not in reached:
                reached.add(nxt)
                frontier.append(nxt)
    assert reached == set(states)
    partner_classes = {}
    for state in states:
        partners = frozenset(y for y in states if linked(state, y))
        partner_classes.setdefault(partners, []).append(state)
    assert sorted(tuple(row) for row in partner_classes.values()) == [
        tuple((t, label) for label in range(3)) for t in range(p)
    ]
    assert block[0][0] != block[1][0]
    for t, label in states:
        assert linked((t, label), involution((t, label)))
    print("The actual state graph recovers a four-cycle from shared partners.")
    print("The block needs synchronized permutations and all return pairs stay in one sector.")


def check_nondiagonal_isolation():
    word = close((A, B), root(3))
    baseline = recurrence(word, root(3))[:-1]
    source, target = 2, 1
    out = []
    for j in range(2):
        original = sum(baseline[j::2])
        decorated = sum(c*(source if t == 0 else target)
                        for t, c in enumerate(baseline) if t % 2 == j)
        out.append((decorated-target*original) % FIELD)
    assert out == [source-target, 0]
    print("An unequal identity comparison isolates a single coordinate by subtraction.")


def independent_unary(source, target):
    """Realize alpha(a)u_X=alpha(b)u_Y for a target-incidence label."""
    alpha = (1, -1)
    left = [(a, x) for a, x in product((0, 1), range(len(source)))]
    right = [(a, x) for a, x in product((0, 1), range(len(target)))]
    left.sort(key=lambda ax: alpha[ax[0]]*source[ax[1]])
    right.sort(key=lambda ax: alpha[ax[0]]*target[ax[1]])
    assert len(left) == len(right)
    return dict(zip(left, right)), alpha


def prescribed_step(incoming, source, target):
    # On a one-star independent comparison, the other entries may
    # satisfy a genuine cancellation at just one end.
    unary, alpha = independent_unary(source, target)
    assert len(set(unary.values())) == len(unary)
    assert all(alpha[a]*source[x] == alpha[b]*target[y]
               for (a, x), (b, y) in unary.items())
    # Two marked origins are remaining letters and keep their letters
    # in the special comparison. Their state maps are not involutions.
    def mark_maps(states, back=False):
        offsets = (-1, -2) if back else (1, 2)
        return tuple((s+d) % 3 for s, d in zip(states, offsets))

    zeta_ord, zeta_fix, lam = root(4), root(8), root(3)
    eta = zeta_ord*zeta_fix*pow(lam, -1, FIELD) % FIELD
    length = lcm(4*EXPONENT, 4, 8, 3)
    if incoming:
        period = (B, A, B, compose(A, B))
    else:
        period = (compose(A, B), B, A, B)
    gates = period*(length//len(period))
    gs = prefixes(gates)
    assert gs[-1] == ID
    special = length-1 if incoming else 1
    assert gs[special] == (inverse(gates[-1]) if incoming else gates[0])
    for i, g in enumerate(gates):
        assert compose(inverse(gs[i]), gs[i+1]) == g
    slot_marks = tuple((i % 3, (i+1) % 3) for i in range(length))
    source_marks = slot_marks[special]
    target_marks = mark_maps(source_marks)
    if incoming:
        # At the anchor the independent factor is the target. The
        # penultimate replacement uses the inverse special comparison.
        zero = tuple(target_marks if i == special else u for i, u in enumerate(slot_marks))
        before = tuple(mark_maps(u, back=True) if i == special else u for i, u in enumerate(zero))
        assert before == slot_marks and mark_maps(before[special]) == zero[special]
        negative_time, positive_time = length-1, 0
    else:
        zero = slot_marks
        after = tuple(mark_maps(u) if i == special else u for i, u in enumerate(zero))
        assert after[special] == target_marks
        assert all(after[i] == zero[i] for i in range(length) if i != special)
        negative_time, positive_time = 0, 1

    # Sum independent systems, with one prescribed state at each marked
    # vertex. Each spectator has its same nonzero sum at both readings.
    spectator = prod(1+i % 7 for i in range(1, length) if i != special) % FIELD
    q_minus, q_plus = sum(source), sum(target)
    raw_minus = spectator*q_minus*pow(eta, -negative_time, FIELD) % FIELD
    raw_plus = spectator*q_plus*pow(eta, -positive_time, FIELD)*zeta_fix % FIELD
    factor = spectator*pow(eta, -negative_time, FIELD) % FIELD
    expected_plus = lam*pow(zeta_ord, -1, FIELD)*q_plus % FIELD
    assert (raw_minus*pow(factor, -1, FIELD) % FIELD,
            raw_plus*pow(factor, -1, FIELD) % FIELD) == (q_minus % FIELD, expected_plus)
    return q_minus, q_plus


def check_prescriptions():
    cases = (((1, 1, 1), (1, 1, -1)), ((1, 1), (1, -1)), ((1, -1), (1, 1)))
    for incoming in (False, True):
        assert [prescribed_step(incoming, x, y) for x, y in cases] == [(3, 1), (2, 0), (0, 2)]
    # An extra link carries two marks of increment one. An ordinary
    # neighbor of increment zero kills the opposite-side contribution.
    def survives(times, length=8):
        a, b, fixed = (t % length for t in times)
        return a == b and b == fixed

    assert survives((0, 0, 0)) and not survives((1, 1, 0)) and not survives((-1, -1, 0))
    print("Outgoing and incoming replacements preserve spectator marks and cancel the fixed-copy factor.")
    print("Both orientations retain the prescribed pairs (3,1), (2,0) and (0,2) before root rescaling.")
    print("Mixed indicators kill either opposite reading while the two linked marks stay synchronized.")


if __name__ == "__main__":
    check_types()
    check_spans()
    check_local_link()
    check_nondiagonal_isolation()
    check_prescriptions()
