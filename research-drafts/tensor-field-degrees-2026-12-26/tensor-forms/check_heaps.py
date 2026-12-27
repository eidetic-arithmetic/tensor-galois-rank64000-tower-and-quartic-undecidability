"""Exact heap and permutation-form checks, using a common quadratic involution.

The sets at a face retain the labels at supports containing the face, as
in Tensor-Forms. Use the nonidentity element for Q(sqrt(2))/Q throughout.
A permutation form here has all pair sizes one and zero scalar class, so
compatible equivariant permutations give its comparison. Signs are kept
until free reduction when testing whether the involution fixes a word.
"""

from itertools import combinations, product


def require(condition, description):
    if not condition:
        raise AssertionError(description)


class CompleteGraphDiagram:
    """Three disjoint sites per edge and one parent support per vertex."""

    def __init__(self, vertices, colors):
        self.vertices = vertices
        self.colors = tuple(colors)
        self.edges = tuple(combinations(range(vertices), 2))
        self.triples = tuple(frozenset(range(3 * e, 3 * e + 3)) for e in range(len(self.edges)))
        self.parents = tuple(frozenset().union(*(self.triples[e] for e, endpoints in enumerate(self.edges)
                                                if v in endpoints)) for v in range(vertices))
        self.supports = self.parents + self.triples
        self.sites = tuple(range(3 * len(self.edges)))

    def assignments(self):
        return product(*([self.colors] * self.vertices + [(0, 1)] * len(self.edges)))

    def involution(self, assignment):
        child = tuple(assignment[self.vertices + e] ^ (assignment[u] == assignment[v])
                      for e, (u, v) in enumerate(self.edges))
        return (*assignment[:self.vertices], *child)

    def coordinates(self, face):
        return tuple(i for i, support in enumerate(self.supports) if face <= support)

    def restrict(self, assignment, face):
        return tuple(assignment[i] for i in self.coordinates(face))

    def faces(self, max_size):
        return tuple(frozenset(face) for size in range(1, max_size + 1)
                     for face in combinations(self.sites, size))


def reduce_word(letters):
    result = []
    for letter, sign in letters:
        if result and result[-1] == (letter, -sign):
            result.pop()
        else:
            result.append((letter, sign))
    return tuple(result)


def read_word(word, restrict):
    return reduce_word((restrict(letter), sign) for letter, sign in word)


def check_alternating(word):
    require(bool(word) and len(word) % 2 == 1, "heap word must have odd length")
    require(tuple(sign for _, sign in word) == tuple((-1)**i for i in range(len(word))),
            "heap word signs must alternate")
    require(reduce_word(word) == word, "word must already be reduced")


def cone(diagram, local_word):
    """Fill other coordinates with a base assignment and add one edge at a time."""
    base = (1,) * diagram.vertices + (0,) * len(diagram.edges)
    letters = []
    for edge, (u, v) in enumerate(diagram.edges):
        for (left, right, child), sign in local_word:
            filled = list(base)
            filled[u], filled[v], filled[diagram.vertices + edge] = left, right, child
            letters.append((tuple(filled), sign))
        letters.append((base, -1))
    return reduce_word([*letters, (base, 1)])


def verify_coning(diagram, local_word):
    word = cone(diagram, local_word)
    check_alternating(word)
    conjugate = read_word(word, diagram.involution)
    require(word != conjugate, "global word itself cannot be fixed")
    parent_word = (((1,), 1),)
    empty_word = (((), 1),)
    for support in diagram.parents:
        require(read_word(word, lambda letter: diagram.restrict(letter, support)) == parent_word,
                "every ancestor projection is the color-one letter")
    readings = {}
    for face in diagram.faces(3):
        coordinates = diagram.coordinates(face)
        if len(coordinates) == 3:
            child = coordinates[2] - diagram.vertices
            require(face <= diagram.triples[child], "three-coordinate face belongs to one edge")
            expected = local_word
        elif len(coordinates) == 1:
            require(coordinates[0] < diagram.vertices, "one-coordinate face reads a parent")
            expected = parent_word
        else:
            require(not coordinates, "no other intersection pattern occurs")
            expected = empty_word
        read = lambda letter: diagram.restrict(letter, face)
        require(read_word(word, read) == read_word(conjugate, read) == expected,
                "word and its conjugate have the same prescribed face projection")
        readings[face] = expected
    restrictions = 0
    for face, face_word in readings.items():
        if len(face) == 1:
            continue
        for site in face:
            smaller = face - {site}
            larger_reading = diagram.coordinates(smaller)
            projection = tuple(larger_reading.index(i) for i in diagram.coordinates(face))
            require(read_word(readings[smaller], lambda a: tuple(a[i] for i in projection)) == face_word,
                    "immediate projection of local words agrees after reduction")
            restrictions += 1
    return word, len(readings), restrictions


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(permutation):
    result = [0] * len(permutation)
    for i, value in enumerate(permutation):
        result[value] = i
    return tuple(result)


def evaluate_word(word, comparison, size):
    result = tuple(range(size))
    for parameter, sign in reversed(word):
        transform = comparison(parameter)
        result = compose(transform if sign == 1 else inverse(transform), result)
    return result


def check_noncommuting_comparison(diagram, local_word, global_word):
    # R and S use three parent labels and six child labels (digit and bit).
    # In R the child bit flips at left parent 1; in S it flips at left parent 2.
    states = tuple(product((1, 2, 3), (1, 2, 3), (1, 2, 3), (0, 1)))
    indices = {state: i for i, state in enumerate(states)}
    first_swap = (2, 1, 3)
    second_swap = (1, 3, 2)
    cycle = (2, 3, 1)
    parent_maps = {1: first_swap, 2: cycle, 3: cycle}
    child_maps = {(1, 2): first_swap, (3, 2): second_swap, (3, 1): cycle}
    child_result = (3, 1, 2)

    def transform(parameter, state):
        c_u, c_v, label = parameter
        x_u, x_v, digit, bit = state
        if c_u != c_v and label == 1:
            child_map = cycle
        else:
            child_map = child_maps.get((c_u, c_v), (1, 2, 3))
        return parent_maps[c_u][x_u - 1], parent_maps[c_v][x_v - 1], child_map[digit - 1], bit

    def compare(parameter):
        return tuple(indices[transform(parameter, state)] for state in states)

    def act(state, distinguished):
        x_u, x_v, digit, bit = state
        return x_u, x_v, digit, bit ^ (x_u == distinguished)

    def conjugate_parameter(parameter):
        c_u, c_v, label = parameter
        return c_u, c_v, label ^ (c_u == c_v)

    comparison_checks = 0
    for edge, (u, v) in enumerate(diagram.edges):
        for parameter in product(diagram.colors, diagram.colors, (0, 1)):
            translated = compare(parameter)
            require(len(set(translated)) == len(states), "local comparison is a bijection")
            for state in states:
                image = transform(parameter, state)
                require(act(image, 2) == transform(conjugate_parameter(parameter), act(state, 1)),
                        "comparison commutes with quadratic action on the product")
                require(image[:2] == tuple(parent_maps[c][x - 1] for c, x in zip(parameter, state[:2])),
                        "local parent maps depend only on the corresponding parent labels")
                comparison_checks += 1
        projected = tuple((diagram.restrict(letter, diagram.triples[edge]), sign)
                          for letter, sign in global_word)
        expected = evaluate_word(local_word, compare, len(states))
        require(evaluate_word(projected, compare, len(states)) == expected,
                "coned word gives the same local comparison before projection reduction")
        require(evaluate_word(read_word(global_word, diagram.involution),
                              lambda a: compare((a[u], a[v], a[diagram.vertices + edge])), len(states)) == expected,
                "conjugating the global word leaves its local comparisons unchanged")
        for state, output in zip(states, expected):
            x_u, x_v, digit, bit = state
            require(states[output] == (first_swap[x_u - 1], first_swap[x_v - 1], child_result[digit - 1], bit),
                    "alternating word swaps 1 and 2 on parents and cycles the child digit")
            require(act(states[output], 2) == states[expected[indices[act(state, 1)]]],
                    "assembled local comparison descends")

    reordered = local_word[::-1]
    check_alternating(reordered)
    require(evaluate_word(local_word, compare, len(states)) != evaluate_word(reordered, compare, len(states)),
            "the two noncommuting factors cannot be interchanged")
    # A whole assignment exists uniquely once the shared parents and child labels are chosen.
    # Follow a concrete one along all 23 letters, using inverses at the negative positions.
    parent = (1, 2, 3, 1)
    child = tuple((1 + e % 3, e % 2) for e in range(len(diagram.edges)))
    start = (parent, child)
    for parameter, sign in reversed(global_word):
        next_parent = {}
        next_child = []
        for e, (u, v) in enumerate(diagram.edges):
            local_parameter = diagram.restrict(parameter, diagram.triples[e])
            permutation = compare(local_parameter)
            if sign == -1:
                permutation = inverse(permutation)
            x_u, x_v, digit, bit = states[permutation[indices[(parent[u], parent[v], *child[e])]]]
            for i, x_i in ((u, x_u), (v, x_v)):
                require(next_parent.setdefault(i, x_i) == x_i, "local maps agree at every shared parent")
            next_child.append((digit, bit))
        parent = tuple(next_parent[i] for i in range(diagram.vertices))
        child = tuple(next_child)
    require(parent == tuple(first_swap[x - 1] for x in start[0]), "global parent outputs")
    require(child == tuple((child_result[digit - 1], bit) for digit, bit in start[1]), "global child outputs")
    print(f"K4 alternating comparison: {comparison_checks} equivariant local checks; parent (12), child (132).")
    print("Interchanging noncommuting factors changes the map; a full assignment replays through all 23 letters.")


def check_k4():
    diagram = CompleteGraphDiagram(4, (1, 2, 3))
    require(len(diagram.sites) == 18 and all(len(support) == 9 for support in diagram.parents),
            "six disjoint edge triples and four size-nine supports")
    assignments = tuple(diagram.assignments())
    require(len(assignments) == 5184 and not any(diagram.involution(a) == a for a in assignments),
            "no 3-coloring of K4 gives a fixed assignment")
    for triple in diagram.triples:
        readings = {diagram.restrict(a, triple) for a in assignments}
        fixed = {diagram.restrict(a, triple) for a in assignments
                 if diagram.restrict(diagram.involution(a), triple) == diagram.restrict(a, triple)}
        require(len(readings) == 18 and len(fixed) == 12, "exact conditional edge action")
    local_word = (((1, 2, 0), 1), ((3, 2, 0), -1), ((3, 1, 0), 1))
    check_alternating(local_word)
    require(all(p[0] != p[1] for p, _ in local_word), "each chosen child label is fixed")
    for i in (0, 1):
        require(read_word(local_word, lambda a: a[i]) == ((1, 1),), "parent projection reduces to color one")
    word, faces, restrictions = verify_coning(diagram, local_word)
    require(len(word) == 23 and (faces, restrictions) == (987, 2754), "exact word and face counts")
    print("K4: 18 sites, 5184 assignments, no fixed assignment, and 12 fixed labels per edge triple.")
    print(f"The three-letter edge words cone to {len(word)} letters; {faces} faces and {restrictions} restrictions agree.")
    check_noncommuting_comparison(diagram, local_word, word)


def xor(left, right):
    return tuple(a ^ b for a, b in zip(left, right))


def binary_span(vectors):
    span = {(0,) * len(vectors[0])}
    for vector in vectors:
        span |= {xor(element, vector) for element in span}
    return span


def check_parity_obstruction(diagram):
    # A fixed reduced word has only fixed letters. Its mod-2 count has odd total.
    fixed = tuple((a, b, z) for a, b, z in product((0, 1), repeat=3) if a != b)
    possible = set()
    for use in product((0, 1), repeat=len(fixed)):
        if sum(use) % 2:
            possible.add(tuple(sum(include * letter[i] for include, letter in zip(use, fixed)) % 2
                               for i in (0, 1)))
    require(possible == {(0, 1), (1, 0)}, "each mod-2 parent projection requires opposite parities")
    rows = [tuple(int(i in edge) for i in range(diagram.vertices)) + (1,) for edge in diagram.edges]
    totals = tuple(sum(row[i] for row in rows) % 2 for i in range(diagram.vertices + 1))
    require(totals == (0, 0, 0, 1), "sum of K3 equations gives 0=1")
    require(not any(all((a[u], a[v]) in possible for u, v in diagram.edges)
                    for a in product((0, 1), repeat=diagram.vertices)), "no compatible heap projection even mod 2")
    print("K3: each edge requires opposite mod-2 parent parities; the three equations sum to 0=1.")


def check_translation_torsors(diagram):
    # The odd/even distribution quotient retains total mass, each parent color moment,
    # and each child-label moment. The quadratic action sends z_e to z_e + mass + m_u + m_v.
    assignments = tuple(diagram.assignments())
    quotient = binary_span([(1, *a) for a in assignments])
    require(quotient == set(product((0, 1), repeat=7)), "the joint quotient has all independent coordinates")
    zero = tuple(q[1:] for q in sorted(quotient) if q[0] == 0)
    one = tuple(q[1:] for q in sorted(quotient) if q[0] == 1)
    require(zero == one == assignments, "both torsors have 64 assignments")
    for e, triple in enumerate(diagram.triples):
        local = sorted({diagram.restrict(a, triple) for a in assignments})
        require(len(binary_span([(1, *a) for a in local])) == 16, "eight assignments of each local mass")
        require(diagram.coordinates(triple) == (*diagram.edges[e], diagram.vertices + e),
                "local quotient shares exactly the two parent coordinates")

    def involution(mass, a):
        child = tuple(a[diagram.vertices + e] ^ mass ^ a[u] ^ a[v] for e, (u, v) in enumerate(diagram.edges))
        return (*a[:diagram.vertices], *child)

    fixed_r = sum(involution(0, r) == r for r in zero)
    fixed_s = sum(involution(1, s) == s for s in one)
    require((fixed_r, fixed_s) == (16, 0), "the two forms are distinct on fixed complete assignments")
    translate = {}
    for a in assignments:
        require(involution(1, a) == diagram.involution(a), "the odd torsor has the multiplier action")
        for r in zero:
            s = xor(a, r)
            translate[a, r] = (a, s)
            require(xor(a, s) == r, "translation is its own inverse in the two affine fibres")
            require(involution(1, s) == xor(diagram.involution(a), involution(0, r)),
                    "translation is equivariant")
    require(len(set(translate.values())) == 4096, "translation gives a complete product bijection")
    local_checks = 0
    for face in diagram.faces(3):
        projected_actions = ({}, {})
        for mass in (0, 1):
            for assignment in assignments:
                old = diagram.restrict(assignment, face)
                new = diagram.restrict(involution(mass, assignment), face)
                require(projected_actions[mass].setdefault(old, new) == new,
                        "the two actions descend to the face")
        even_action, odd_action = projected_actions
        for a, r in product(odd_action, even_action):
            require(odd_action[xor(a, r)] == xor(odd_action[a], even_action[r]),
                    "the coordinatewise translation descends equivariantly on each face")
            local_checks += 1
        for site in face:
            if len(face) == 1:
                continue
            smaller = face - {site}
            larger_reading = diagram.coordinates(smaller)
            indices = [larger_reading.index(i) for i in diagram.coordinates(face)]
            larger = {diagram.restrict(a, smaller) for a in assignments}
            for a, r in product(larger, repeat=2):
                require(tuple(xor(a, r)[i] for i in indices) == xor(tuple(a[i] for i in indices),
                                                                  tuple(r[i] for i in indices)),
                        "projection between faces commutes with coordinatewise translation")
    require(all(len({diagram.restrict(a, frozenset({site})) for a in assignments}) == 8 for site in diagram.sites),
            "both forms have dimension eight at every site")
    print("K3 translation torsors: R and S have 64 assignments and site dimension 8 at all 9 sites.")
    print(f"Their fixed-assignment counts are {fixed_r} and {fixed_s}; XOR gives 4096 equivariant product matches.")
    print(f"The same translation gives {local_checks} equivariant checks on faces of sizes one through three.")


def main():
    check_k4()
    triangle = CompleteGraphDiagram(3, (0, 1))
    check_parity_obstruction(triangle)
    check_translation_torsors(triangle)
    print("All finite heap and translation-torsor checks passed.")


if __name__ == "__main__":
    main()
