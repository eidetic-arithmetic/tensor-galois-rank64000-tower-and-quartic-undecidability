"""Exact marked packet and external inclusion-tree replays."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random


def contains(a, b):
    return a & b == b


def noncrossing(a, b):
    return not a & b or contains(a, b) or contains(b, a)


def bit(mask, vertex):
    return int(bool(mask & (1 << vertex)))


def mask_of(vertices):
    return sum(1 << i for i in vertices)


def boundary(mask, edges):
    return {i for i, (a, b) in enumerate(edges) if bit(mask, a) != bit(mask, b)}


def external(cut, family, universe):
    """Return the signed pieces indexed by retained new cuts."""
    kept = {universe: 0}
    kept.update({w: int(contains(cut, old)) for w, old in family.items()
                 if noncrossing(old, cut)})
    children = defaultdict(list)
    for w in kept.keys() - {universe}:
        above = [v for v in kept if v != w and contains(v, w)]
        children[min(above, key=int.bit_count)].append(w)
    pieces = {}
    for w, c in kept.items():
        region = cut & w
        for child in children[w]:
            region = (region & ~child) | (child if kept[child] else 0)
        pieces[w] = (w ^ region if c else region, 1-2*c)
    return pieces


def permitted_edges(family, n):
    """The largest edge set permitted by all gradient hypotheses."""
    return [(x, y) for x, y in combinations(range(n), 2)
            if all(bit(w, x) == bit(w, y) or bit(old, x) != bit(old, y)
                   for w, old in family.items())]


def check_external(cut, family, universe, n, edges):
    pieces = external(cut, family, universe)
    assert all(sum(sign*bit(piece, v) for piece, sign in pieces.values()) == bit(cut, v)
               for v in range(n))
    for piece, _ in pieces.values():
        assert not piece & 1
        assert boundary(piece, edges) <= boundary(cut, edges)
        assert all(noncrossing(piece, w) for w in pieces)
    return pieces


def external_examples():
    # The full path is permitted, the child contributes a negative sign.
    family = {0b1100: 0b0010}
    path = [(0, 1), (1, 2), (2, 3)]
    assert set(path) <= set(permitted_edges(family, 4))
    pieces = check_external(0b0110, family, 0b1111, 4, path)
    assert pieces == {0b1111: (0b1110, 1), 0b1100: (0b1000, -1)}

    # Retaining a crossing old cut would introduce an extra edge of change.
    cut, old = 0b1100, 0b0110
    pieces = check_external(cut, {old: old}, 0b1111, 4, [(2, 3)])
    assert set(pieces) == {0b1111}
    incorrectly_kept = cut & old
    assert boundary(incorrectly_kept, [(2, 3)]) == {0}
    assert not boundary(cut, [(2, 3)])
    print("A literal path needs a negative term. Retaining a crossing node would add a boundary edge.")


def relabel(mask, permutation):
    return mask_of(permutation[i] for i in range(len(permutation)) if bit(mask, i))


def laminar_families(n):
    choices = tuple(range(2, 1 << n, 2))
    families = [()]
    for w in choices:
        families += [family+(w,) for family in families if all(noncrossing(w, v) for v in family)]
    group = tuple((0,)+p for p in permutations(range(1, n)))
    for family in families:
        if family == min(tuple(sorted(relabel(w, p) for w in family)) for p in group):
            yield family


def exhaustive_external():
    n = 4
    universe = (1 << n)-1
    cuts = tuple(range(0, 1 << n, 2))
    checked = Counter()
    for new in laminar_families(n):
        checked["families"] += 1
        for olds in product(cuts[1:], repeat=len(new)):
            family = dict(zip(new, olds))
            edges = permitted_edges(family, n)
            pieces = {c: check_external(c, family, universe, n, edges) for c in cuts}
            checked["assignments"] += 1
            for c, d in combinations(cuts, 2):
                if not noncrossing(c, d):
                    continue
                for (p, sp), (q, sq) in product(pieces[c].values(), pieces[d].values()):
                    assert noncrossing(p, q)
                    checked["pairs"] += 1
                    if p and q and sp != sq:
                        checked["opposite signs"] += 1
    assert checked["opposite signs"]
    print(f"Exhaustion checks {checked['assignments']} old assignments on "
          f"{checked['families']} four-vertex laminar families up to relabeling.")
    print(f"All {checked['pairs']} noncrossing piece comparisons pass, including opposite signs.")


def random_external():
    rng = Random(14026)
    types = Counter()
    max_length = 0
    for _ in range(2000):
        n = rng.randrange(5, 11)
        universe = (1 << n)-1
        new = []
        for w in rng.sample(range(2, 1 << n, 2), min(50, (1 << (n-1))-1)):
            if all(noncrossing(w, v) for v in new):
                new.append(w)
        family = {w: 2*rng.randrange(1, 1 << (n-1)) for w in new}
        edges = permitted_edges(family, n)
        c = 2*rng.randrange(0, 1 << (n-1))
        option = rng.randrange(4)
        q = 2*rng.randrange(0, 1 << (n-1))
        d = (q & ~c, q | c, q & c, c)[option]
        pc = check_external(c, family, universe, n, edges)
        pd = check_external(d, family, universe, n, edges)
        max_length = max(max_length, len(pc), len(pd))
        for s, t in product(pc, pd):
            a, _ = pc[s]
            b, _ = pd[t]
            assert noncrossing(a, b)
            if s == t:
                types["same node"] += 1
            elif not (contains(s, t) or contains(t, s)):
                types["incomparable"] += 1
            else:
                low, high, high_pieces = (s, t, pd) if contains(t, s) else (t, s, pc)
                intervening = any(v != high and contains(high, v) and contains(v, low)
                                   for v in high_pieces)
                types["retained intervening" if intervening else "skipped intervening"] += 1
    assert len(types) == 4 and min(types.values()) and max_length > 6
    print("Another 2,000 larger fixtures exercise equal cuts, both inclusion directions, "
          "and nested paths with and without a retained intervening node.")


class WordTree:
    """A finite rooted tree of word prefixes with letter-permuting symmetry."""

    def __init__(self, tails, translations):
        self.translations = translations
        words = {""}
        for word in tails:
            for perm in translations:
                moved = word.translate(perm)
                words.update(moved[:length] for length in range(1, len(word)+1))
        self.words = tuple(sorted(words, key=lambda w: (len(w), w)))
        self.position = {word: i for i, word in enumerate(self.words)}
        self.edges = tuple((self.position[word[:-1]], i, word[-1])
                           for i, word in enumerate(self.words) if word)
        self.pairs = tuple((x, y) for x, y, _ in self.edges)
        self.actions = tuple(tuple(self.position[word.translate(perm)] for word in self.words)
                             for perm in translations)
        self.universe = (1 << len(self.words))-1

    def cone(self, prefix):
        return mask_of(i for i, word in enumerate(self.words) if word.startswith(prefix))

    def components(self, mask):
        parent = {i: i for i in range(len(self.words)) if bit(mask, i)}
        for x, y, _ in self.edges:
            if x in parent and y in parent:
                parent[y] = parent[x]
        parts = defaultdict(int)
        for y, root in parent.items():
            parts[root] |= 1 << y
        return tuple(parts.values())

    def transport_cut(self, mask, action):
        return relabel(mask, self.actions[action])

    def transport_word(self, word, action):
        return word.translate(self.translations[action])

    def partition(self, cuts, move_mark):
        """Partition the actual components into orbits with their marks."""
        tagged = {(i, piece) for i, cut in cuts.items() for piece in self.components(cut)}
        for i, piece in tagged:
            assert boundary(piece, self.pairs) <= boundary(cuts[i], self.pairs)
        while tagged:
            i, piece = min(tagged)
            orbit = frozenset((move_mark(i, a), self.transport_cut(piece, a))
                              for a in range(len(self.actions)))
            assert orbit <= tagged
            assert all(not p & q for (_, p), (_, q) in combinations(orbit, 2))
            tagged -= orbit
            yield orbit

    def integrate_pair(self, u, v, first_color, second_color, prime):
        x = [0]*len(self.words)
        y = x.copy()
        for a, b, color in self.edges:
            delta = bit(u, b)*bit(v, b)-bit(u, a)*bit(v, a)
            assert not delta or color in (first_color, second_color)
            x[b] = (x[a]+delta*int(color == first_color)) % prime
            y[b] = (y[a]+delta*int(color == second_color)) % prime
        assert all((a+b) % prime == bit(u, i)*bit(v, i) for i, (a, b) in enumerate(zip(x, y)))
        return tuple(x), tuple(y)


def marked_value(packet, mark, vertex):
    return sum(bit(mask, vertex) for old, mask in packet if mark == old)


def pair_correction(tree, left, right, prime):
    """Construct both integral terms and then the diagonal-zero remainder."""
    primal, dual = {}, {}
    for i, j in product(left, right):
        primal[i, j], dual[j, i] = tree.integrate_pair(left[i], right[j], i[-1], j[-1], prime)
    stats = Counter()

    def one_side(values, other_values, old_right):
        b_cuts = {}
        for j, old in old_right.items():
            extra = 0
            for (jj, _), f in other_values.items():
                if jj == j:
                    extra |= mask_of(k for k, v in enumerate(f) if v)
            b_cuts[j] = old | extra
            for (i, jj), f in values.items():
                if jj == j:
                    assert contains(b_cuts[j], mask_of(k for k, v in enumerate(f) if v))
            assert boundary(b_cuts[j], tree.pairs) <= boundary(old, tree.pairs)
            stats["enlarged"] += int(b_cuts[j] != old)
        stats["overlaps"] += sum(bool(a & b) for a, b in combinations(b_cuts.values(), 2))

        for packet in tree.partition(b_cuts, tree.transport_word):
            def move_mark(mark, action):
                i, j, m = mark
                return (tree.transport_word(i, action), tree.transport_word(j, action),
                        tree.transport_cut(m, action))

            for level in range(1, prime):
                cuts = {(i, j, m): m & mask_of(k for k, v in enumerate(f) if v == level)
                        for (i, j), f in values.items()
                        for jj, m in packet if jj == j}
                for orbit in tree.partition(cuts, move_mark):
                    yield level, frozenset((tag[0], part) for tag, part in orbit), packet

    corrections = list(one_side(primal, dual, right))
    corrections.extend((a, q, p) for a, p, q in one_side(dual, primal, left))
    factors = [(1, frozenset(left.items()), frozenset(right.items()))]
    factors.extend((-a, p, q) for a, p, q in corrections)
    size = len(tree.words)
    for i, j, v in product(left, right, range(size)):
        assert sum(a*marked_value(p, i, v)*marked_value(q, j, v)
                   for a, p, q in factors) % prime == 0

    def types(side, old):
        grouped = defaultdict(dict)
        for mark in old:
            signatures = defaultdict(list)
            for v in range(size):
                key = tuple(marked_value(term[side], mark, v) for term in factors)
                if any(key):
                    signatures[key].append(v)
            for key, vertices in signatures.items():
                grouped[key][mark] = mask_of(vertices)
        return grouped

    left_types, right_types = types(1, left), types(2, right)
    stats["corrections"] = len(corrections)
    for sig1, sig2 in product(left_types, right_types):
        weight = sum(term[0]*a*b for term, a, b in zip(factors, sig1, sig2)) % prime
        if not weight:
            continue
        assert all(not a & b for a, b in product(left_types[sig1].values(), right_types[sig2].values()))
        for p in tree.partition(left_types[sig1], tree.transport_word):
            for q in tree.partition(right_types[sig2], tree.transport_word):
                corrections.append((weight, p, q))
                stats["remainder"] += 1
    return corrections, stats


def packet_fixture():
    tree = WordTree(("eaac", "eacacdc", "ecacaa", "eccac", "eadaa", "edcaa"),
                    tuple(str.maketrans("abcdef", s)
                          for s in ("abcdef", "badcef", "abcdfe", "badcfe")))
    u = (tree.cone("ea") & ~tree.cone("eaa") & ~tree.cone("eaca")) | tree.cone("eca")
    v = (tree.cone("ec") & ~tree.cone("ecc")) | (tree.cone("eac") & ~tree.cone("eacac"))
    v |= tree.cone("ebdbdc")
    left = {tree.transport_word("ea", a): tree.transport_cut(u, a) for a in range(4)}
    right = {tree.transport_word("ec", a): tree.transport_cut(v, a) for a in range(4)}
    assert Counter(mark[-1] for mark in left) == {"a": 2, "b": 2}
    assert Counter(mark[-1] for mark in right) == {"c": 2, "d": 2}
    assert all(noncrossing(x, y) and not x & y
               for packet in (left, right) for x, y in combinations(packet.values(), 2))
    assert not noncrossing(u, v)
    for mark, cut in tuple(left.items())+tuple(right.items()):
        assert all(tree.edges[i][2] == mark[-1] for i in boundary(cut, tree.pairs))
    for prime in (2, 3, 5):
        output, stats = pair_correction(tree, left, right, prime)
        assert stats["enlarged"] and stats["overlaps"] and stats["remainder"]
        for _, p, q in output:
            for packet, old in ((p, left), (q, right)):
                assert all(boundary(cut, tree.pairs) <= boundary(old[mark], tree.pairs)
                           for mark, cut in packet)
                assert all(not a & b for (_, a), (_, b) in combinations(packet, 2))
                assert all(frozenset((tree.transport_word(i, t), tree.transport_cut(c, t)) for i, c in packet)
                           == packet for t in range(4))
            assert all(noncrossing(a, b) for (_, a), (_, b) in product(p, q))
        for (i, u), (j, v), x, y in product(left.items(), right.items(), range(len(tree.words)),
                                            range(len(tree.words))):
            value = sum(a*marked_value(p, i, x)*marked_value(q, j, y) for a, p, q in output)
            assert value % prime == bit(u, x)*bit(v, y)
        print(f"Over F_{prime}, the marked expansion has {stats['corrections']} integral terms "
              f"and {stats['remainder']} remainder terms. Enlarged packets overlap before partitioning.")
    return tree


def external_packets():
    alphabet = "abcdefghop"
    translations = tuple(str.maketrans(alphabet, row)
                         for row in ("abcdefghop", "badcefhgpo", "abcdfeghop", "badcfehgpo"))
    end = "ecoaaoggc"
    tree = WordTree((end,), translations)

    old1 = tree.cone("ecoa") & ~tree.cone("ecoaa")
    new1 = tree.cone("ecoaa")
    old2 = tree.cone("ecoaaog") & ~tree.cone("ecoaaogg")
    new2 = tree.cone("ecoaaogg")
    family = {tree.transport_cut(new, a): tree.transport_cut(old, a)
              for new, old in ((new1, old1), (new2, old2))
              for a in range(4)}
    assert all(noncrossing(a, b) for a, b in combinations(family, 2))
    assert all(boundary(new, tree.pairs) <= boundary(old, tree.pairs) for new, old in family.items())
    c = tree.cone("ec") & ~tree.cone(end)
    d = tree.cone("eco") & ~tree.cone("ecoaao")
    c_packet = {tree.transport_word("ec", a): tree.transport_cut(c, a) for a in range(4)}
    d_packet = {tree.transport_word("eo", a): tree.transport_cut(d, a) for a in range(4)}
    assert all(noncrossing(u, v) for u, v in product(c_packet.values(), d_packet.values()))

    def expand(packet):
        pieces = {(mark, node, part, sign)
                  for mark, old in packet.items()
                  for node, (part, sign) in check_external(old, family, tree.universe,
                                                          len(tree.words), tree.pairs).items()
                  if part}
        remaining = pieces.copy()
        groups = []
        while remaining:
            mark, node, part, sign = min(remaining)
            orbit = frozenset((tree.transport_word(mark, a), tree.transport_cut(node, a),
                               tree.transport_cut(part, a), sign) for a in range(4))
            assert orbit <= remaining
            assert all(not x & y for (_, _, x, _), (_, _, y, _) in combinations(orbit, 2))
            remaining -= orbit
            groups.append((sign, frozenset((i, u) for i, _, u, _ in orbit)))
        for mark, old in packet.items():
            for v in range(len(tree.words)):
                assert sum(sign*marked_value(group, mark, v) for sign, group in groups) == bit(old, v)
        for color in {mark[-1] for mark in packet}:
            for v in range(len(tree.words)):
                assert sum(sign*sum(bit(cut, v) for i, cut in group if i[-1] == color)
                           for sign, group in groups) == sum(bit(old, v) for i, old in packet.items()
                                                           if i[-1] == color)
        return pieces, groups

    cp, co = expand(c_packet)
    dp, do = expand(d_packet)
    assert all(noncrossing(a, b) for (_, _, a, _), (_, _, b, _) in product(cp, dp))
    assert all(noncrossing(part, new) for _, _, part, _ in cp | dp for new in family)
    assert Counter(s for s, _ in co) == Counter(s for s, _ in do) == {-1: 1, 1: 1}
    print("Two equivariant external slots split into one positive and one negative packet each.")
    print("The replay checks each marked sum, each color sum, and compatibility after the split.")


def prime_enriched_quotient():
    # The two cyclic exponent coordinates alone admit fixed points.
    # Adjoin the F_2 primitive along the first color from all nine starts.
    starts = tuple(product(range(3), repeat=2))
    positions = {q: i for i, q in enumerate(starts)}

    def add(q, r):
        return tuple((a+b) % 3 for a, b in zip(q, r))

    def indicator(q):
        return int(q[0] != 0 and q[1] != 0)

    def difference(q, r):
        return mask_of(i for i, start in enumerate(starts)
                       if indicator(add(start, q)) != indicator(add(start, r)))

    swap_starts = tuple(positions[(y, x)] for x, y in starts)

    def step(state, label):
        q, acc = state
        shift = (1, 0) if label == 0 else (0, 1)
        r = add(q, shift)
        return r, acc ^ difference(q, r) if label == 0 else acc

    def exchange(state):
        q, acc = state
        complementary = difference((0, 0), q) ^ acc
        return q[::-1], relabel(complementary, swap_starts)

    identity = ((0, 0), 0)
    states = {identity}
    frontier = [identity]
    for state in frontier:
        for label in (0, 1):
            target = step(state, label)
            if target not in states:
                states.add(target)
                frontier.append(target)
    for state in states:
        assert exchange(state) in states
        assert exchange(exchange(state)) == state
        assert all(exchange(step(state, label)) == step(exchange(state), 1-label)
                   for label in (0, 1))
        assert bit(step(state, 1)[1], 0) == bit(state[1], 0)
        q, acc = state
        assert bit(acc, 0) ^ bit(difference((0, 0), q) ^ acc, 0) == indicator(q)
    assert {q for q, _ in states} == set(starts)
    assert {q for q, acc in states if exchange((q, acc)) == (q, acc)} == {(0, 0)}
    print(f"The prime-enriched quotient has {len(states)} states. Its exchange has no fixed lifts "
          "above either nonzero diagonal exponent pair.")


if __name__ == "__main__":
    external_examples()
    exhaustive_external()
    random_external()
    packet_fixture()
    external_packets()
    prime_enriched_quotient()
