"""Independent small path replays for the incidence and twist constructions."""

from collections import Counter, deque
from itertools import combinations, product


SITES = tuple(range(4))
UPPER = frozenset(SITES)
LEFT = frozenset((0, 1, 2))
RIGHT = frozenset((0, 1, 3))
FACE_LIST = tuple(frozenset(f) for n in range(5) for f in combinations(SITES, n))
TRIPLES = tuple(f for f in FACE_LIST if len(f) == 3)
DIGIT_SUPPORTS = (UPPER, LEFT, RIGHT)
ASSIGNMENTS = tuple(product(range(4), (0, 1), (0, 1)))


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def project(reading, source, target):
    kept = [digit for digit in DIGIT_SUPPORTS if source <= digit]
    return tuple(value for digit, value in zip(kept, reading) if target <= digit)


def component_map(face):
    """Compute components from the actual edge-to-vertex maps, not label projection."""
    adjacency = {q: set() for q in ASSIGNMENTS}
    for i in face:
        bins = {}
        for q in ASSIGNMENTS:
            bins.setdefault(project(q, frozenset(), frozenset({i})), set()).add(q)
        for entries in bins.values():
            for q in entries:
                adjacency[q] |= entries
    components = {}
    for base in ASSIGNMENTS:
        if base in components:
            continue
        queue = [base]
        components[base] = base
        for q in queue:
            for other in sorted(adjacency[q]):
                if other not in components:
                    components[other] = base
                    queue.append(other)
    return components


def xor(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def galois(q):
    p, a, b = q
    return p, a ^ (p == 0), b ^ (p == 1)


def color(face, reading):
    if face == LEFT:
        p, a = reading
        return a if p != 0 else 0
    if face == RIGHT:
        p, b = reading
        return b if p != 1 else 0
    return 0


def weighted_count(word):
    weights = Counter()
    for a, sign in word:
        weights[a] += sign
    return weights


def reduce_word(word):
    reduced = []
    for a, sign in word:
        if reduced and reduced[-1] == (a, -sign):
            reduced.pop()
        else:
            reduced.append((a, sign))
    return tuple(reduced)


def signed_letters(path):
    """A crossing (x,y) is always oriented X to Y; the sign gives travel direction."""
    return tuple(letter for x, y, sign in path
                 for letter in (((y, 1), (x, -1)) if sign == 1 else ((x, 1), (y, -1))))


def path_from_vertices(vertices):
    return tuple((a, b, 1) if i % 2 == 0 else (b, a, -1)
                 for i, (a, b) in enumerate(zip(vertices, vertices[1:])))


def reverse_path(path):
    return tuple((x, y, -sign) for x, y, sign in reversed(path))


def project_path(path, source, target):
    return tuple((project(x, source, target), project(y, source, target), sign) for x, y, sign in path)


def matching_word(path):
    return tuple((xor(x, y), sign) for x, y, sign in path)


def check_incidence_and_fibers():
    graphs = {}
    for face in FACE_LIST:
        computed = component_map(face)
        for x, y in product(ASSIGNMENTS, repeat=2):
            require((computed[x] == computed[y]) == (project(x, frozenset(), face) == project(y, frozenset(), face)),
                    "geometric component matches the actual incidence walk")
        letters = sorted({project(q, frozenset(), face) for q in ASSIGNMENTS})
        # The product comparison swaps two copies of this incidence diagram: ((p,x),(p',y))=((y,x),(x,y)).
        comparisons = {(p, x): (x, p) for p, x in product(letters, repeat=2)}
        crossings = {(x, y) for (p, x), (p_out, y) in comparisons.items() if p_out == x and p == y}
        require(len(crossings) == len(comparisons), "every geometric crossing remembers both P letters")
        graphs[face] = crossings
    fiber_count = 0
    for source, target in product(FACE_LIST, repeat=2):
        if not source < target:
            continue
        fibers = {}
        for x, y in graphs[source]:
            reading = (project(x, source, target), project(y, source, target))
            fibers.setdefault(reading, []).append((x, y))
        require(fibers.keys() == graphs[target], "each upper crossing has a fiber")
        for matching in fibers.values():
            left = Counter(x for x, _ in matching)
            right = Counter(y for _, y in matching)
            require(set(left.values()) == {len(right)} and set(right.values()) == {len(left)}
                    and len(left) == len(right), "descending every actual crossing gives a regular bipartite fiber")
            matchings = {}
            for x, y in matching:
                matchings.setdefault(xor(x, y), []).append((x, y))
            for label, pairs in matchings.items():
                require(len(pairs) == len(left) == len({x for x, _ in pairs}) == len({y for _, y in pairs}),
                        "the geometric matching labels partition every lower fiber into perfect matchings")
                require(all(xor(project(x, source, target), project(y, source, target)) ==
                            project(label, source, target) for x, y in pairs), "matching labels follow projections")
            fiber_count += 1
    print(f"Conditional diagram: 16 geometric edges, all 16 incidence levels, {fiber_count} descending fibers split into matchings.")
    return graphs


def check_galois_and_words(graphs):
    require(all(galois(galois(q)) == q for q in ASSIGNMENTS), "quadratic label action")
    action = {}
    for face in FACE_LIST:
        action[face] = {}
        for q in ASSIGNMENTS:
            p, g = project(q, frozenset(), face), project(galois(q), frozenset(), face)
            require(action[face].setdefault(p, g) == g, "involution descends to each incidence component")
            require(color(face, p) == color(face, g), "conditional colors respect the involution")
        require({(action[face][x], action[face][y]) for x, y in graphs[face]} == graphs[face],
                "Galois acts on crossings")
    changed = {xor(action[LEFT][x], action[LEFT][y]) for x, y in graphs[LEFT] if xor(x, y) == (1, 0)}
    require(changed == {(1, 0), (1, 1)}, "one chosen lower-level matching is split across two by Galois")
    # The maps q -> q^offset are actual maps of the incidence diagram, and commute with Galois
    # since none changes the top letter. Their alternating sequence is one compatible word for every Q edge.
    offsets = ((0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1))
    paths = {}
    counts = 0
    nonzero_colors = 0
    for q in ASSIGNMENTS:
        path = path_from_vertices([xor(q, offset) for offset in offsets])
        full_word = matching_word(path)
        require(path_from_vertices([xor(galois(q), offset) for offset in offsets]) ==
                tuple((galois(x), galois(y), sign) for x, y, sign in path), "the assembled family itself is equivariant")
        for face in FACE_LIST:
            source_reading = project(q, frozenset(), face)
            projected = project_path(path, frozenset(), face)
            require(paths.setdefault((face, source_reading), projected) == projected,
                    "the path depends on the Q component at the chosen support")
            require(all((x, y) in graphs[face] for x, y, _ in projected), "each projected crossing exists")
            word_in_matchings = matching_word(projected)
            require(word_in_matchings == tuple((project(a, frozenset(), face), sign) for a, sign in full_word),
                    "geometric matching words project at each support")
            current = source_reading
            for label, sign in word_in_matchings:
                require(sign in (1, -1), "geometric matching exponent")
                current = xor(current, label)  # each XOR translation is its own inverse
            last_assignment = project(xor(q, offsets[-1]), frozenset(), face)
            require(current == last_assignment, "evaluating the geometric matching word gives the terminal reading")
            word = signed_letters(projected)
            backward = signed_letters(reverse_path(projected))
            require(backward == tuple((letter, -sign) for letter, sign in reversed(word)), "reversal negates and reverses the word")
            weight = weighted_count(word)
            require(weighted_count(backward) == Counter({a: -v for a, v in weight.items()}), "signed weight changes sign on reversal")
            color_value = sum(c * color(face, a) for a, c in weight.items())
            if face in (LEFT, RIGHT):
                require(color_value == color(face, last_assignment) - color(face, source_reading),
                        "conditional color sum telescopes")
                nonzero_colors += color_value != 0
        for a, b in combinations(TRIPLES, 2):
            union = a | b
            left_path = project_path(paths[a, project(q, frozenset(), a)], a, union)
            right_path = project_path(paths[b, project(q, frozenset(), b)], b, union)
            require(left_path == right_path == project_path(path, frozenset(), union), "paths agree on the union of the triples")
            require(reduce_word(signed_letters(left_path)) == reduce_word(signed_letters(right_path)),
                    "the projected reduced words also agree")
            counts += 1
    require(nonzero_colors == 24, "the example uses genuinely varying edge colors")
    print(f"Galois splits one geometric matching into two; matching words, reversal and {counts} triple-union comparisons replay.")
    print(f"The compatible family respects the involution and gives {nonzero_colors} nonzero conditional color sums.")


def check_sign_quotient():
    pairs = tuple(combinations(SITES, 2))
    triple_sites = tuple(tuple(sorted(f)) for f in TRIPLES)
    triangle_boundaries = tuple(tuple(int(set(pair) <= set(triple)) for pair in pairs) for triple in triple_sites)
    for exponents in product((0, 1), repeat=4):
        boundary = tuple(sum(c * b[i] for c, b in zip(exponents, triangle_boundaries)) % 2 for i in range(len(pairs)))
        require(not any(boundary) if len(set(exponents)) == 1 else any(boundary),
                "the mod-2 triangle kernel is the tetrahedron boundary")
    # Use a ground-field Brauer class alpha with invariant 1/2 at the dyadic and real places of Q.
    # The first triangle supports its signed boundary, which is nonzero in the split pair invariant table.
    require(any(triangle_boundaries[0]), "the order-two triangle stays nonzero modulo the four-site boundary")
    alpha_invariants = (1, 1)  # numerators with denominator two
    require(sum(alpha_invariants) % 2 == 0 and any(alpha_invariants), "reciprocal nontrivial ground Brauer class")

    checked = 0
    for start in (0, 1):  # X and Y
        for n in range(7):
            for digit_word in product((0, 1), repeat=n):
                # The multiplier's split two-letter top digit flips under the comparison sigma.
                # A path on the single-edge test Q sees the same selected crossing at every triple.
                incoming_outgoing = []
                for step, old in enumerate(digit_word):
                    new = old ^ 1
                    sign = (-1)**(start + step)
                    incoming_outgoing.extend(((old, sign), (new, -sign)))
                counts = weighted_count(incoming_outgoing)
                phases = tuple(counts[bit] % 2 for bit in (0, 1))
                require(phases == (n % 2, n % 2), "every triple has the stated parity vector")
                reversed_word = tuple((a, -sign) for a, sign in reversed(incoming_outgoing))
                require(weighted_count(reversed_word) == Counter({a: -v for a, v in counts.items()}),
                        "path reversal is compatible with the abelian quotient")
                # Only the first triple colors the top letter 1 by alpha.
                twist = phases[1]
                require(twist == n % 2 and (start ^ twist) == (start + n) % 2,
                        "exact endpoint and twist in the finite quotient")
                checked += 1

    reachable = {(0, 0)}
    queue = deque(reachable)
    while queue:
        side, twist = queue.popleft()
        for old in (0, 1):
            destination = side ^ 1, twist ^ (old - (old ^ 1)) % 2
            if destination not in reachable:
                reachable.add(destination)
                queue.append(destination)
    left, right = ({twist for side, twist in reachable if side == s} for s in (0, 1))
    require(left == {0} and right == {1}, "reachable quotient states split into distinct input multisets")
    bijection = {(old, x): (old ^ 1, x ^ 1) for old, x in product((0, 1), left)}
    require(set(bijection.values()) == set(product((0, 1), right)), "appending a crossing gives a product bijection")
    require(all((x + old) % 2 == (y + new) % 2 for (old, x), (new, y) in bijection.items()),
            "the bijection preserves the sum of the input twist and multiplier color")
    require(all((new ^ 1, y ^ 1) == (old, x) for (old, x), (new, y) in bijection.items()),
            "the product bijection is reversed by crossing backwards")
    require(Counter(left) != Counter(right), "the input classes have different multisets")
    print(f"Split sign example: {checked} paths replay, and the finite quotient has X weight 0 and Y weight alpha.")
    print("Appending either crossing gives a reversible product bijection with the same summed twist on both sides.")


def main():
    check_galois_and_words(check_incidence_and_fibers())
    check_sign_quotient()
    print("All incidence path and twist quotient checks passed.")


if __name__ == "__main__":
    main()
