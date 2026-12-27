"""Exact D8 coset and signed-face regression for nilpotent-words.tex."""

from collections import Counter, deque
from itertools import combinations, product


SIZE = 5
MASK = (1 << SIZE) - 1
BITS = tuple(range(MASK + 1))
LETTERS = tuple(product((0, 1), repeat=3))
ZERO = (0, 0, 0)
CENTRAL = (0, 0, 1)


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def times(left, right):
    a, b, t = left
    c, d, u = right
    return a ^ c, b ^ d, t ^ u ^ (a & d)


def inverse(letter):
    a, b, t = letter
    return a, b, t ^ (a & b)


def rotate(bits):
    return ((bits << 1) & MASK) | (bits >> (SIZE - 1))


def neighbors(bits):
    return rotate(bits) ^ (bits >> 1) ^ ((bits & 1) << (SIZE - 1))


def q(bits):
    return (bits & rotate(bits)).bit_count() % 2


def at(bits, i):
    return (bits >> i) & 1


def line(a, t):
    b = neighbors(a)
    return tuple((at(a, i), at(b, i), at(t, i)) for i in range(SIZE))


def coset(delta):
    return {line(a, t) for a, t in product(BITS, repeat=2) if t.bit_count() % 2 == (delta ^ q(a))}


def check_cosets():
    for a, b, c in product(LETTERS, repeat=3):
        require(times(times(a, b), c) == times(a, times(b, c)), "D8 multiplication is associative")
    require(all(times(a, inverse(a)) == times(inverse(a), a) == ZERO for a in LETTERS), "D8 inverses")
    require(sum(times(a, a) == ZERO and a != ZERO for a in LETTERS) == 5, "five involutions identify D8")
    for a, c in product(BITS, repeat=2):
        require(q(a ^ c) == (q(a) ^ q(c) ^ ((a & neighbors(c)).bit_count() % 2)), "quadratic polarization")
        require(neighbors(a ^ c) == neighbors(a) ^ neighbors(c), "the defining graph is a subgroup")
        # Multiplication adds the two t-parities and the bit product in the display above.
        for left, right in product((0, 1), repeat=2):
            t_product = left ^ right ^ ((a & neighbors(c)).bit_count() % 2)
            require((t_product ^ q(a ^ c)) == (left ^ q(a)) ^ (right ^ q(c)), "coset character is additive")
    base, odd = coset(0), coset(1)
    shift = (CENTRAL, ZERO, ZERO, ZERO, ZERO)
    require({tuple(times(a, b) for a, b in zip(shift, row)) for row in base} == odd, "literal coset translation")
    pair_checks = 0
    for rows in (base, odd):
        require(len(rows) == 512, "coset cardinality")
        for i, j in combinations(range(SIZE), 2):
            require({(row[i], row[j]) for row in rows} == set(product(LETTERS, repeat=2)), "full pair projection")
            pair_checks += 1
    print(f"D8: two cosets of 512 rows, additive coset character, and all {pair_checks} pair projections full.")
    return base, odd


def row_masks(matrix):
    return tuple((matrix >> (SIZE * i)) & MASK for i in range(SIZE))


def pack(rows):
    return sum(row << (SIZE * i) for i, row in enumerate(rows))


def transpose(matrix):
    rows = row_masks(matrix)
    return pack(tuple(sum(at(row, j) << i for i, row in enumerate(rows)) for j in range(SIZE)))


def multiply_m(matrix):
    return pack(tuple(map(neighbors, row_masks(matrix))))


def dual_multiply_m(matrix):
    return transpose(multiply_m(transpose(matrix)))


def span(generators):
    values = {0}
    for v in generators:
        values |= {u ^ v for u in values}
    return values


def matrix_character(matrix):
    return sum(map(q, row_masks(matrix) + row_masks(transpose(matrix)))) % 2


def check_actual_variables():
    rotations = [pack(tuple(1 << ((i + shift) % SIZE) for i in range(SIZE))) for shift in range(SIZE)]
    reflections = [pack(tuple(1 << ((shift - i) % SIZE) for i in range(SIZE))) for shift in range(SIZE)]
    commuting = span(rotations + reflections)
    one_entry = [1 << j for j in range(SIZE**2)]
    images = span([multiply_m(x) ^ dual_multiply_m(x) for x in one_entry])
    require(len(images) == 2**16 and len(commuting) == 2**9, "commutator rank 16 and dihedral basis rank 9")
    for a in commuting:
        by_rows = multiply_m(a)
        by_columns = dual_multiply_m(a)
        require(by_rows == by_columns, "all 512 matrices give consistent second bits")
        require(matrix_character(a) == 0, "commuting matrix has even sum of the ten q-values")
        row_totals = [q(row) ^ (i == 0) for i, row in enumerate(row_masks(a))]
        column_totals = [q(column) for column in row_masks(transpose(a))]
        require((sum(row_totals) - sum(column_totals)) % 2 == 1,
                "the 25 actual third bits cannot satisfy both row and column equations")
    print("25 actual variables: 512 commuting first-bit matrices; every third-bit balance is 0=1.")


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def first_bit_weights():
    weights = Counter({0: 1})
    for size in (2, 3):
        for i in range(SIZE):
            support = sum(1 << ((i + offset) % SIZE) for offset in range(size))
            for sub in submasks(support):
                weights[sub] += (-1)**(size - sub.bit_count())
    require(sum(weights.values()) == 1, "signed first-bit mass has total one")
    require(sum(n * q(a) for a, n in weights.items()) % 2 == 1, "signed quadratic parity is rebalanced")
    for i in range(SIZE):
        marginal = Counter()
        for a, n in weights.items():
            marginal[at(a, i), at(neighbors(a), i)] += n
        require(marginal == Counter({(0, 0): 1}), "first two bits have unit marginal at zero")
    return weights


def third_bit_counts(weights, diagonal):
    adjacency = {}
    requested = {}
    for a in BITS:
        left = (a,)
        requested[left] = weights[a] * q(a) % 2
        for i in range(SIZE):
            right = i, at(a, i), at(neighbors(a), i)
            requested[right] = int(right == (diagonal, 0, 0))
            adjacency.setdefault(left, []).append(right)
            adjacency.setdefault(right, []).append(left)
    root = (0,)
    requested[root] += 1 - sum(requested[(a,)] for a in BITS)
    require(requested[root] % 2 == 0, "root adjustment preserves its required parity")
    parents = {root: None}
    tree = [root]
    for vertex in tree:
        for other in adjacency[vertex]:
            if other not in parents:
                parents[other] = vertex
                tree.append(other)
    require(len(tree) == 52, "signed marginal graph is connected")
    totals = dict(requested)
    counts = Counter()
    for vertex in reversed(tree[1:]):
        parent = parents[vertex]
        a, marginal = (vertex, parent) if len(vertex) == 1 else (parent, vertex)
        counts[a[0], marginal[0]] = totals[vertex]
        totals[parent] -= totals[vertex]
    require(totals[root] == 0, "both sides of the transportation equations have total one")
    for a in BITS:
        require(sum(counts[a, i] for i in range(SIZE)) == requested[(a,)], "source weights have prescribed parity")
    for i, a_i, b_i in product(range(SIZE), (0, 1), (0, 1)):
        require(sum(counts[a, i] for a in BITS if (at(a, i), at(neighbors(a), i)) == (a_i, b_i)) ==
                int((i, a_i, b_i) == (diagonal, 0, 0)), "all target transportation marginals")
    return counts


def lift_parity_counts(n, marginals, parity):
    base = parity
    result = Counter({base: n})

    def add_difference(i, j, plus, coefficient):
        other = next(k for k in range(SIZE) if k not in (i, j))
        if plus:
            shared = parity << other
            left, right = shared | (1 << i) | (1 << j), shared
        else:
            shared = (parity ^ 1) << other
            left, right = shared | (1 << i), shared | (1 << j)
        require(left.bit_count() % 2 == right.bit_count() % 2 == parity, "allowed generators of the parity lattice")
        result[left] += coefficient
        result[right] -= coefficient

    remaining = tuple(m - n * at(base, i) for i, m in enumerate(marginals))
    anchor = SIZE - 1
    for i, coefficient in enumerate(remaining[:-1]):
        add_difference(i, anchor, False, coefficient)
    total = sum(remaining)
    require(total % 2 == 0, "target vector is in the even-total difference lattice")
    add_difference(0, anchor, True, total // 2)
    add_difference(0, anchor, False, -total // 2)
    require(sum(result.values()) == n, "parity lift preserves signed mass")
    require(all(sum(w for t, w in result.items() if at(t, i)) == m for i, m in enumerate(marginals)),
            "actual signed t-vectors have the desired marginals")
    return result


def signed_line(diagonal, delta, rows):
    if delta:
        weights = Counter({line(0, 1 << diagonal): 1})
    else:
        first = first_bit_weights()
        third = third_bit_counts(first, diagonal)
        weights = Counter()
        for a in BITS:
            lifted = lift_parity_counts(first[a], tuple(third[a, i] for i in range(SIZE)), q(a))
            for t, coefficient in lifted.items():
                weights[line(a, t)] += coefficient
    require(sum(weights.values()) == 1, "signed line weights have total one")
    require(all(row in rows for row, c in weights.items() if c), "line weights are supported on the chosen coset")
    for i in range(SIZE):
        marginal = Counter()
        for row, n in weights.items():
            marginal[row[i]] += n
        require(marginal == Counter({CENTRAL if i == diagonal else ZERO: 1}), "full one-position signed marginal")
    return weights


def check_signed_faces(base, odd):
    triples = tuple(frozenset(range(3 * i, 3 * i + 3)) for i in range(2 * SIZE))
    variables = tuple((i, j) for i, j in product(range(SIZE), repeat=2))
    supports = {v: triples[v[0]] | triples[SIZE + v[1]] for v in variables}
    line_weights = tuple(signed_line(i % SIZE, i == 0, odd if i == 0 else base) for i in range(2 * SIZE))
    variable_weights = {v: CENTRAL if v[0] == v[1] else ZERO for v in variables}

    def labels(face):
        return tuple(v for v in variables if face <= supports[v]) + tuple(
            (SIZE, i) for i, triple in enumerate(triples) if face <= triple)

    faces = {frozenset(face) for face in combinations(range(3 * len(triples)), 3)}
    faces |= {frozenset(face) for support in supports.values() for size in range(4, len(support) + 1)
              for face in combinations(support, size)}
    data = {}
    for face in faces:
        face_labels = labels(face)
        if face in triples:
            i = triples.index(face)
            require(len(face_labels) == 6 and face_labels[-1] == (SIZE, i), "each actual line has five parents and its bit")
            data[face] = Counter({(*row, 0): w for row, w in line_weights[i].items() if w})
        else:
            require(len(face_labels) <= 1, "cross-face sees at most one variable")
            data[face] = Counter({tuple(variable_weights[v] for v in face_labels): 1})
        require(sum(data[face].values()) == 1, "every signed face has total mass one")
    checks = 0
    for larger in faces:
        if len(larger) == 3:
            continue
        for site in larger:
            smaller = larger - {site}
            old = labels(smaller)
            indices = tuple(old.index(a) for a in labels(larger))
            projected = Counter()
            for reading, n in data[smaller].items():
                projected[tuple(reading[i] for i in indices)] += n
            require(projected == data[larger], "the weights project along every one-site extension")
            checks += 1
    require(any(w < 0 for weights in line_weights for w in weights.values()), "the witness uses genuinely signed weights")
    print(f"Signed marginals: ten line lifts on 30 actual sites; {len(faces)} face arrays and {checks} nontrivial projections agree.")


def main():
    base, odd = check_cosets()
    check_actual_variables()
    check_signed_faces(base, odd)
    print("All D8 cancellation-obstruction checks passed.")


if __name__ == "__main__":
    main()
