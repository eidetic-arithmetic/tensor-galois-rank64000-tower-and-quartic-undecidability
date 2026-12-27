"""Exact finite checks of nested support inversion, Fourier lifts and actions."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import lcm


CHAIN = (0, 1, 3)
DIAMOND = (0, 4, 8, 12, 28)
IDEALS = tuple(a | b for a, b in product(CHAIN, DIAMOND))
FULL = 31
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def contains(a, b):
    return a & b == b


def sum6(exponents):
    return tuple(sum(ROOTS[e % 6][i] for e in exponents) for i in (0, 1))


def trace(phase, modulus):
    if modulus == 2:
        return (-1) ** phase
    a, b = ROOTS[phase % 6]
    return 2 * a + b


def multiply6(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + b * d


def fourier():
    checks = 0
    for m in (2, 6):
        for number in (1, 2, 3):
            tags = tuple(product(range(m), repeat=number))
            for phase in range(m):
                lifted = [8 + trace(phase - sum(tag), m) for tag in tags]
                if m == 6:
                    powers = [sum(tag) for tag, n in zip(tags, lifted) for _ in range(n)]
                    answer = sum6(powers)
                    assert answer == multiply6((m ** number, 0), ROOTS[phase])
                else:
                    assert sum((-1) ** sum(t) * n for t, n in zip(tags, lifted)) == m ** number * (-1) ** phase
                for prescribed in product(*(tuple(range(m)) + (None,) for _ in range(number))):
                    if None in prescribed:
                        assert sum(trace(phase - sum(t), m) for t in tags
                                   if all(x is None or x == y for x, y in zip(prescribed, t))) == 0
                    checks += 1
    print(f"Fourier orthogonality: {checks} prescribed-tag marginals over mu_2 and mu_6")


def nested_chain():
    # Top to middle to bottom. At the top, roots 0,2,4 cancel exactly
    # but a partial letter contributes to all applicable lower indicators.
    rows = []
    for b, t in product(range(2), range(3)):
        exponents = (0, 2, 4) if t == 2 else (0, 2, 4, 0)
        if t == 1:
            exponents = tuple(x + 3 for x in exponents)
        rows.extend((b, t, FULL, "top", e) for e in exponents)
        rows.append((b, t, 15, "top", None))
    middle = {}
    for b, t in product(range(2), range(3)):
        fiber = [r for r in rows if r[:2] == (b, t)]
        n = tuple(sum(contains(d, r) for _, _, d, _, _ in fiber) for r in IDEALS)
        a = sum6(e for _, _, d, _, e in fiber if d == FULL)
        assert n[-1] == (3 if t == 2 else 4)
        assert a == ((0, 0) if t == 2 else ((1, 0) if t == 0 else (-1, 0)))
        # Opposite signs have the same representative modulo roots.
        # One middle label differs at bottom letter 1.
        label = "second" if (b, t) == (1, 1) else "first"
        middle[b, t] = n, a, label
    collapsed = {}
    for b in range(2):
        for n, _, label in [middle[b, t] for t in range(3)]:
            coefficients = [a for n2, a, j in [middle[b, t] for t in range(3)] if n == n2 and label == j]
            collapsed[b, n, label] = tuple(map(sum, zip(*coefficients)))
    assert all(value == (0, 0) for key, value in collapsed.items() if key[0] == 0)
    assert {value for key, value in collapsed.items() if key[0] == 1} == {(0, 0), (1, 0), (-1, 0)}
    # Compare every kept coordinate with an unnested sum over all original tuples.
    for (b, n, label), value in collapsed.items():
        original = sum6(e for c, t, d, _, e in rows
                        if c == b and d == FULL and (middle[b, t][0], middle[b, t][2]) == (n, label))
        assert original == value
    assert sum6(e for b, _, d, _, e in rows if b == 1 and d == FULL) == (0, 0)

    # Actual occurrences, including a repeat of one type. Testing "some"
    # greatest indicator gives false positives whenever just one copy is zero.
    false_positive = 0
    for a, b, c in product((None, 0, 3), repeat=3):
        full = all(e is not None for e in (a, b, c))
        wrong = (a is not None or b is not None) and c is not None
        false_positive += wrong and not full
        assert (sum6((a + b + c,)) != (0, 0) if full else False) == full
    assert false_positive == 8
    print("Nested chain: six upper fibers and two middle fibers agree with direct sums")
    print("  a positive full count can have zero Fourier coefficient; the second elimination cancels one fiber")
    print("  retaining labels prevents false cancellation in the other fiber; OR of repeated occurrences yields 8 false positives")


# The two fixed letters have the same label and fully supported product
# signs + and -. For the first fixed letter the two occurrences of type 0
# each carry phase -1. The action replay also gives letters 4 and 5 full
# support, but they do not count in the H-fixed weighted sum.
# The last two columns are the phases of the two relation types.
LETTERS = (
    (0, 0, FULL, 0, 1, 0),
    (1, 0, FULL, 0, 0, 1),
    (3, 0, 7,    1, 0, 0),
    (2, 0, 11,   2, 1, 1),
    (5, 1, 7,    3, 0, 0),
    (4, 2, 7,    3, 0, 0),
)
OCCURRENCES = (0, 0, 1)
TOP_BITS = (1, 4)


class Lift:
    """Exhaustive record counts, with the actual action and trace correction."""

    def __init__(self, action):
        self.size = 2 if action else 1
        self.subgroups = tuple(range(self.size))
        self.full = (1 << (5 * self.size)) - 1
        self.ideals = tuple(sum(r << (5 * i) for i, r in enumerate(parts))
                            for parts in product(IDEALS, repeat=self.size))
        self.fixed = {
            t: tuple(r for r in self.ideals if not t or self.move_mask(r) == r)
            for t in self.subgroups
        }
        self.tags = tuple(product((0, 1), repeat=len(OCCURRENCES) * self.size))
        self.gt = {
            (t, r): tuple(u for u in self.fixed[t] if u != r and contains(u, r))
            for t in self.subgroups for r in self.fixed[t]
        }
        self.base, self.k = {}, {}
        for t in reversed(self.subgroups):
            for r in sorted(self.fixed[t], key=int.bit_count, reverse=True):
                big = sum(self.k[t, u] for u in self.gt[t, r])
                higher = sum(self.k[s, r] + 1 for s in self.subgroups if s > t and r in self.fixed[s])
                self.k[t, r] = 2 + big + higher
                for z in range(3):
                    difference = self.k[t, r] * self.indicator(t, r, z)
                    difference -= sum(self.base[t, u, z] for u in self.gt[t, r])
                    self.base[t, r, z] = difference
                    assert bool(difference) == self.indicator(t, r, z) and difference >= 0
                    assert sum(self.base[t, u, z] for u in (r,) + self.gt[t, r]) == self.k[t, r] * self.indicator(t, r, z)

    def move_mask(self, mask):
        return ((mask & FULL) << 5) | (mask >> 5)

    @staticmethod
    def move_tuple(values):
        middle = len(values) // 2
        return values[middle:] + values[:middle]

    @staticmethod
    def flip(z):
        return (0, 2, 1)[z]

    def letter(self, c, xi):
        return LETTERS[c][0] if xi else c

    def indicator(self, t, r, z):
        if t and z:
            return False
        limit = self.full if z == 0 else sum(15 << (5 * i) for i in range(self.size))
        return contains(limit, r)

    def is_fixed(self, z, s, tags, t):
        return not t or (z == 0 and self.move_mask(s) == s and self.move_tuple(tags) == tags)

    @cache
    def supports(self, c):
        if self.size == 2 and c in (4, 5):
            return self.full
        return sum(LETTERS[self.letter(c, xi)][2] << (5 * xi) for xi in range(self.size))

    @cache
    def labels(self, c, r):
        unary, lower = [], []
        for xi in range(self.size):
            record = LETTERS[self.letter(c, xi)]
            unary.append(record[3])
            lower.extend(record[3] if r & (1 << (xi * 5 + i)) else -1 for i in range(5))
        return tuple(unary), tuple(lower)

    @cache
    def slots(self, r):
        return tuple(bool(r & (1 << (5 * xi + TOP_BITS[sigma])))
                     for xi in range(self.size) for sigma in OCCURRENCES)

    @cache
    def tag_phases(self, c):
        return tuple(LETTERS[self.letter(c, xi)][4 + sigma]
                     for xi in range(self.size) for sigma in OCCURRENCES)

    def record(self, c, z, s, tags):
        r = s & self.supports(c)
        wanted = tuple((tag + phase) % 2 if used else -1
                       for tag, phase, used in zip(tags, self.tag_phases(c), self.slots(r)))
        return LETTERS[c][1], z, r, self.labels(c, r), wanted

    def translate_record(self, record):
        p, z, r, label, tags = record
        return (self.flip(p), self.flip(z), self.move_mask(r),
                tuple(self.move_tuple(part) for part in label), self.move_tuple(tags))

    def trace_part(self, side, t, z, s, tags):
        if side == 0 and t == self.size - 1 and z == 0 and s == self.full:
            return trace(-sum(tags[:len(OCCURRENCES)]), 2)
        return 0

    def mark(self, side, t, z, s, tags):
        return self.base[t, s, z] + self.trace_part(side, t, z, s, tags)

    @cache
    def counts(self, t, p, r, label):
        """N restricted from a containing index, independent of state data."""
        values = Counter()
        for c, (move, q, _, _, _, _) in enumerate(LETTERS):
            if p == q and (not t or c == move) and contains(self.supports(c), r) and self.labels(c, r) == label:
                for u in (r,) + self.gt[t, r]:
                    if contains(self.supports(c), u):
                        values[u] += 1
        return values

    @cache
    def mobius(self, t, r, u):
        if r == u:
            return 1
        return -sum(self.mobius(t, r, v) for v in (r,) + self.gt[t, r]
                    if u != v and contains(u, v))

    def predicted(self, side, t, record):
        p, z, r, label, tags = record
        free = tags.count(-1) // (2 if t else 1)
        n = self.counts(t, p, r, label)
        base = 2 ** free * sum(self.mobius(t, r, u) * self.k[t, u] * self.indicator(t, u, z) * number
                               for u, number in n.items())
        weighted = 0
        if side == 0 and t == self.size - 1 and z == 0 and r == self.full:
            for c, (move, q, _, _, _, _) in enumerate(LETTERS):
                if p == q and (not t or c == move) and self.supports(c) == r and self.labels(c, r) == label:
                    # Full support prescribes the tags; divide by the old phase.
                    weighted += trace(sum(self.tag_phases(c)[:len(OCCURRENCES)]) - sum(tags[:len(OCCURRENCES)]), 2)
        return base, weighted

    def check(self):
        parts = {}
        fibers = {}
        overcounts = 0
        signed_terms = 0
        if self.size == 2:
            assert self.supports(4) == self.full and LETTERS[4][0] != 4
            assert not any(c == move and p == 1 and self.supports(c) == self.full
                           for c, (move, p, *_) in enumerate(LETTERS))
        for t in self.subgroups:
            total = [Counter(), Counter()]
            division = [defaultdict(lambda: [0, 0]), defaultdict(lambda: [0, 0])]
            for z, r, tags in product(range(3), self.fixed[t], self.tags):
                if not self.is_fixed(z, r, tags, t):
                    continue
                base = self.base[t, r, z]
                left_trace = self.trace_part(0, t, z, r, tags)
                if self.size == 2 and t == 0 and self.is_fixed(z, r, tags, 1):
                    for side in (0, 1):
                        assert self.mark(side, 0, z, r, tags) >= self.mark(side, 1, z, r, tags) >= 0
                if not base:
                    assert left_trace == 0
                    continue
                for c, (move, _, _, _, _, _) in enumerate(LETTERS):
                    if t and c != move:
                        continue
                    record = self.record(c, z, r, tags)
                    for side in (0, 1):
                        upgrade = left_trace if side == 0 else 0
                        division[side][record][0] += base
                        division[side][record][1] += upgrade
                        signed_terms += upgrade != 0
            for side in (0, 1):
                for record, (base, weighted) in division[side].items():
                    assert self.predicted(side, t, record) == (base, weighted)
                    assert weighted == 0  # cancellation must occur separately in each record
                    total[side][record] = base + weighted
                    overcounts += bool(t and record[-1].count(-1) and base)
            for (p, z, r, label, tags), value in total[0].items():
                image = (self.flip(p), self.flip(z), r, label, tags)
                assert total[1][image] == value
                if self.size == 2:
                    translated = self.translate_record((p, z, r, label, tags))
                    assert total[0][translated] == total[1][translated] == value
            assert len(total[0]) == len(total[1])
            parts[t] = len(total[0])
            fibers[t] = total
        assert signed_terms > 0
        if self.size == 2:
            assert overcounts > 0
        print(f"{'C2 action' if self.size == 2 else 'trivial action'}: {parts} record counts by subgroup; {signed_terms} signed trace terms")
        if overcounts:
            print(f"  treating free slots as independent overcounts {overcounts} side-record counts at the nontrivial subgroup")
            # Realize and compare the scaled fiber over every record orbit.
            matched = 0
            for record, size in fibers[0][0].items():
                translated = self.translate_record(record)
                if record > translated:
                    continue
                p, z, r, label, tags = record
                image = self.flip(p), self.flip(z), r, label, tags
                if record == translated:
                    fixed = fibers[1][0][record]
                    other_fixed = fibers[1][1][image]
                    left_orbits = (2 * fixed, size - fixed)
                    right_orbits = (2 * other_fixed, fibers[0][1][image] - other_fixed)
                    assert left_orbits == right_orbits and min(left_orbits) >= 0
                else:
                    assert fibers[1][0][record] == fibers[1][1][image] == 0
                    assert self.translate_record(image) == (p, z, *translated[2:])
                matched += 1
            print(f"  {matched} scaled record orbits have matching fixed and free fiber multiplicities")

        # The old contributing assignments use only fully supported, fixed
        # data. With two differently named roles, the fixed lower state is 0.
        # Scale all marks by 2 to realize H-sets on both sides.
        fixed_total = []
        for side in (0, 1):
            fixed_total.append(sum(2 * self.mark(side, self.size - 1, 0, self.full, tag * self.size)
                                   * (-1) ** sum(tag) for tag in product((0, 1), repeat=len(OCCURRENCES))))
        assert fixed_total == [16, 0]
        self.check_forward()
        return fixed_total

    def check_forward(self):
        """Read subgroup counts from the lifted upper states, then push them down."""
        sums = Counter()
        for t in self.subgroups:
            for z, s, tags in product(range(3), self.fixed[t], self.tags):
                if not self.is_fixed(z, s, tags, t):
                    continue
                for side in (0, 1):
                    mark = self.mark(side, t, z, s, tags)
                    sums[side, t, z, s] += 2 * mark

        state_arrays = {}
        products = 0
        for side, t, z in product((0, 1), self.subgroups, range(3)):
            tag_orbits = len(OCCURRENCES) * self.size // (2 if t else 1)
            for r in self.fixed[t]:
                value = sum(sums[side, t, z, s] for s in (r,) + self.gt[t, r])
                assert value == 2 * 2 ** tag_orbits * self.k[t, r] * self.indicator(t, r, z)
                state_arrays[side, t, z, r] = value
        for t, p, z in product(self.subgroups, range(3), range(3)):
            for r in self.fixed[t]:
                relevant = [self.labels(c, r) for c in range(len(LETTERS))
                            if contains(self.supports(c), r)]
                for label in set(relevant):
                    left = self.counts(t, p, r, label)[r] * state_arrays[0, t, z, r]
                    right = self.counts(t, self.flip(p), r, label)[r] * state_arrays[1, t, self.flip(z), r]
                    assert left == right
                    products += 1
        print(f"  direct forward subgroup sums recover every indicator and check {products} labelled product equations")


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse_permutation(a):
    return tuple(a.index(i) for i in range(len(a)))


def orbit_marks():
    group = tuple(permutations(range(3)))
    one = group[0]
    subgroups = []
    for size in (1, 2, 3, 6):
        for packet in combinations(group, size):
            if one in packet and all(compose(a, b) in packet for a, b in product(packet, repeat=2)):
                subgroups.append(frozenset(packet))

    def conjugate(subgroup, g):
        return frozenset(compose(compose(g, h), inverse_permutation(g)) for h in subgroup)

    def orbit_fixes(stabilizer, subgroup):
        cosets = {frozenset(compose(g, t) for t in stabilizer) for g in group}
        return sum(all(frozenset(compose(t, g) for g in coset) == coset for t in subgroup) for coset in cosets)

    pending = set(subgroups)
    representatives = []
    while pending:
        s = max(pending, key=len)
        representatives.append(s)
        pending -= {conjugate(s, g) for g in group}
    prescribed = {1: 17, 2: 3, 3: 4, 6: 1}
    copies = {}
    for s in representatives:
        remaining = prescribed[len(s)] - sum(n * orbit_fixes(t, s) for t, n in copies.items())
        copies[s] = Fraction(remaining, orbit_fixes(s, s))
        assert copies[s] >= 0
    scale = lcm(*(n.denominator for n in copies.values()))
    assert scale == 6
    for s in subgroups:
        assert sum(scale * n * orbit_fixes(t, s) for t, n in copies.items()) == scale * prescribed[len(s)]
    # Equal cardinality alone cannot construct an equivariant record matching.
    double = frozenset((one, (1, 0, 2)))
    trivial = frozenset((one,))
    assert 2 * orbit_fixes(double, trivial) == orbit_fixes(trivial, trivial) == 6
    assert 2 * orbit_fixes(double, double) == 2 and orbit_fixes(trivial, double) == 0
    print(f"S3 marks: all {len(subgroups)} subgroups, {len(representatives)} conjugacy classes, common denominator {scale}")


def role_transport():
    group = tuple(permutations(range(3)))
    one, transport, own, rename = (0, 1, 2), (1, 0, 2), (0, 2, 1), (1, 2, 0)
    states = tuple(range(4))
    action = lambda g, x: g[x] if x < 3 else x
    nodes = tuple(product(range(2), group))
    adjacency = {node: set() for node in nodes}
    for eta in group:
        clique = [(r, compose(compose(gamma, a), eta))
                  for r, gamma in enumerate((one, rename)) for a in (one, transport)]
        for node in clique:
            adjacency[node].update(clique)
        node, other = (0, eta), (0, compose(own, eta))
        adjacency[node].add(other)
        adjacency[other].add(node)
    reached = {nodes[0]}
    for _ in nodes:
        reached |= set().union(*(adjacency[node] for node in reached))
    assert reached == set(nodes)
    valid = []
    for z, r0, r1 in product(states, repeat=3):
        if (action(transport, z), action(own, r0), z, action(rename, z)) != (z, r0, r0, r1):
            continue
        valid.append((z, r0, r1))
        values = {action(inverse_permutation(eta), (r0, r1)[r]) for r, eta in nodes}
        assert values == {z}
    assert valid == [(3, 3, 3)]
    print("S3 change of names: 12-node role transport graph forces exactly one common fixed assignment")

    # Lift the alphabet to pairs (color, sheet). The projected upper color
    # is eta(d) and the old lower reading uses b gamma q. The order matters.
    checked, wrong_order = 0, 0
    naming = own
    for a, eta, d in product((one, transport), group, range(3)):
        inherited = naming[rename[a[eta[d]]]]
        formula = compose(compose(compose(naming, rename), a), eta)[d]
        assert formula == inherited
        wrong_order += inherited != compose(compose(compose(naming, a), rename), eta)[d]
        checked += 1
    assert wrong_order > 0

    # The lower transition exchanges letter and state equivariantly.
    # Conjugate its letter naming by b and inspect arbitrary input pairs.
    inv_naming = inverse_permutation(naming)
    for p, z, c, x in product(range(3), repeat=4):
        into_old = naming[rename[p]], rename[z]
        matched = (c, x) == into_old
        after = naming[x], inv_naming[c]
        after_match = naming[rename[z]], rename[p]
        assert matched == (after == after_match)
    print(f"  {checked} projected transports; reversing gamma and rho fails in {wrong_order}")


if __name__ == "__main__":
    fourier()
    nested_chain()
    Lift(False).check()
    Lift(True).check()
    print("  the reconstructed fixed state sums are 16 and 0, preserving an actual discrepancy")
    orbit_marks()
    role_transport()
