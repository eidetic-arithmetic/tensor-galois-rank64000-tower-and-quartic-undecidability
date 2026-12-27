"""Exact checks for folded pattern maps and finite kernels of their joins."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from functools import cached_property
from itertools import permutations, product

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form


def reduce_word(word):
    output = []
    for x in word:
        if output and output[-1] == -x:
            output.pop()
        else:
            output.append(x)
    return tuple(output)


def inverse(word):
    return tuple(-x for x in reversed(word))


@dataclass(frozen=True)
class Pattern:
    """The table records the positive state and label for each negative flag."""

    table: tuple

    def __post_init__(self):
        assert sorted(flag for row in self.table for flag in row) == list(product(range(self.size), range(self.degree)))

    @property
    def size(self):
        return len(self.table)

    @property
    def degree(self):
        return len(self.table[0])

    @cached_property
    def backward(self):
        return {(v, b): (u, a) for u, row in enumerate(self.table) for a, (v, b) in enumerate(row)}

    def step(self, side, state, label):
        if side == 0:
            v, b = self.table[state][label]
            return v, b, self.degree * state + label + 1
        u, a = self.backward[state, label]
        return u, a, -(self.degree * u + a + 1)

    def basis(self):
        paths = {(0, 0): ()}
        tree = set()
        pending = deque(paths)
        while pending:
            side, state = pending.popleft()
            for label in range(self.degree):
                other, _, edge = self.step(side, state, label)
                end = (1 - side, other)
                if end not in paths:
                    tree.add(abs(edge))
                    paths[end] = paths[side, state] + (edge,)
                    pending.append(end)
        assert len(paths) == 2 * self.size
        loops = []
        for u, row in enumerate(self.table):
            for label, (v, _) in enumerate(row):
                edge = u * self.degree + label + 1
                if edge not in tree:
                    loops.append(paths[0, u] + (edge,) + inverse(paths[1, v]))
        return tuple(loops)

    def follow(self, word, start=0):
        side, state = 0, start
        path = []
        for letter in word:
            state, _, edge = self.step(side, state, letter)
            path.append(edge)
            side = 1 - side
        return side, state, tuple(path)


def dipole(degree):
    return Pattern((tuple((0, a) for a in range(degree)),))


def project_path(pattern, target, rows, colors, path):
    projected = []
    for edge in path:
        u, a = divmod(abs(edge) - 1, pattern.degree)
        v, b = pattern.table[u][a]
        end, label = target.table[rows[0][u]][colors[a]]
        assert (end, label) == (rows[1][v], colors[b])
        value = target.degree * rows[0][u] + colors[a] + 1
        projected.append(value if edge > 0 else -value)
    return tuple(projected)


def classes(values):
    labels = {a: i for i, a in enumerate(dict.fromkeys(values))}
    return tuple(labels[a] for a in values)


def fold(pattern, target, rows, colors):
    """Compute the kernel identifications and retain null-path witnesses."""
    witnesses = [{(a, a): () for a in range(pattern.size)} for _ in (0, 1)]
    while True:
        old = sum(map(len, witnesses))
        for side, table in enumerate(witnesses):
            for (a, b), prefix in list(table.items()):
                for c in range(pattern.size):
                    if (b, c) in table:
                        table.setdefault((a, c), prefix + table[b, c])
                for label_a, label_b in product(range(pattern.degree), repeat=2):
                    if colors[label_a] != colors[label_b]:
                        continue
                    u, _, e = pattern.step(side, a, label_a)
                    v, _, f = pattern.step(side, b, label_b)
                    path = (-e,) + prefix + (f,)
                    witnesses[1 - side].setdefault((u, v), path)
                    witnesses[1 - side].setdefault((v, u), inverse(path))
        total = sum(map(len, witnesses))
        if old == total:
            break
    for side, table in enumerate(witnesses):
        for (u, v), path in table.items():
            assert rows[side][u] == rows[side][v]
            assert not reduce_word(project_path(pattern, target, rows, colors, path))
    folded_rows = tuple(classes(tuple(min(b for b in range(pattern.size) if (a, b) in table)
                                        for a in range(pattern.size))) for table in witnesses)
    return image_pattern(pattern, folded_rows, colors), folded_rows, total


def image_pattern(pattern, rows, colors):
    data = {}
    for u, row in enumerate(pattern.table):
        for a, (v, b) in enumerate(row):
            start = rows[0][u], colors[a]
            end = rows[1][v], colors[b]
            assert data.setdefault(start, end) == end
    return Pattern(tuple(tuple(data[i, a] for a in sorted(set(colors))) for i in sorted(set(rows[0]))))


def join_equivalences(a, b):
    values = list(range(len(a)))
    for i, j in product(range(len(a)), repeat=2):
        if a[i] == a[j] or b[i] == b[j]:
            low, high = sorted((values[i], values[j]))
            values = [low if v == high else v for v in values]
    return classes(values)


def join(pattern, p_rows, q_rows, p_colors, q_colors):
    rows = tuple(join_equivalences(p, q) for p, q in zip(p_rows, q_rows))
    colors = join_equivalences(p_colors, q_colors)
    return image_pattern(pattern, rows, colors), rows, colors


def right_cosets(groups, generators, automorphisms=()):
    """Build the realization using an indexed multiplication table for N."""
    size = len(groups)
    inv = tuple(row.index(0) for row in groups)
    d = len(generators)
    table = []
    for s in range(size):
        outputs = ((s,) + tuple(groups[s][g] for g in generators)
                   + tuple(groups[inv[g]][s] for g in generators) + tuple(a.index(s) for a in automorphisms))
        table.append(tuple((v, j) for j, v in enumerate(outputs)))
    p = (0,) * (d + 1) + tuple(range(1, d + 1 + len(automorphisms)))
    q = tuple(range(d + 1)) + (0,) * d + tuple(range(d + 1, d + 1 + len(automorphisms)))
    return Pattern(tuple(table)), p, q


def establish(pattern, p, q, targets=None):
    p_target, q_target = targets or (dipole(len(set(p))), dipole(len(set(q))))
    trivial = ((0,) * pattern.size,) * 2
    pf, pr, pn = fold(pattern, p_target, trivial, p)
    qf, qr, qn = fold(pattern, q_target, trivial, q)
    u, ur, uc = join(pattern, pr, qr, p, q)
    return pf, qf, u, pr, qr, ur, uc, pn + qn


def exponent(pattern, target, rows, colors, path, label):
    return sum((1 if e > 0 else -1) for e in project_path(pattern, target, rows, colors, path)
               if (abs(e) - 1) % target.degree == label)


def cyclic_table(n):
    return tuple(tuple((a + b) % n for b in range(n)) for a in range(n))


def cyclic_kernels():
    checks = 0
    for n in range(2, 10):
        pattern, p, q = right_cosets(cyclic_table(n), (1,))
        pf, qf, u, pr, qr, _, uc, witnessed = establish(pattern, p, q)
        assert pf == qf == dipole(2) and u == dipole(1) and uc == (0, 0, 0)
        assert witnessed == 4 * n * n
        vectors = [(exponent(pattern, pf, pr, p, w, 1), exponent(pattern, qf, qr, q, w, 1))
                   for w in pattern.basis()]
        lattice = hermite_normal_form(Matrix(vectors).T)
        assert lattice.rows == lattice.cols == 2 and abs(lattice.det()) == n
        assert all((i - j) % n == 0 for i, j in vectors)
        coordinates = lattice.inv()
        for i, j in product(range(-4, 5), repeat=2):
            in_lattice = all(x.q == 1 for x in coordinates * Matrix((i, j)))
            assert in_lattice == ((i - j) % n == 0)
            checks += 1
        # The opposite-sign pair moves by two sheets. The same-sign pair closes.
        assert pattern.follow((1, 0, 0, 2))[:2] == (0, 2 % n)
        assert pattern.follow((1, 0, 2, 0))[:2] == (0, 0)
    print(f"C2 through C9: eight independent cycle lattices and {checks} target-pair memberships")
    print("  for C2, a generator and identity agree in the joined pattern but fail the finite reading")


def compose(a, b):
    return tuple(a[i] for i in b)


def group_table(group):
    return tuple(tuple(group.index(compose(a, b)) for b in group) for a in group)


def closure(unit, generators, multiply):
    seen = {unit}
    pending = deque(seen)
    while pending:
        a = pending.popleft()
        for b in generators:
            value = multiply(a, b)
            if value not in seen:
                seen.add(value)
                pending.append(value)
    return seen


def evaluate_groups(pattern, group, colors, path):
    value = 0
    for edge in path:
        a = (abs(edge) - 1) % pattern.degree
        h = colors[a]
        value = group[value][h if edge > 0 else group[h].index(0)]
    return value


def nonabelian_kernel():
    group = tuple(permutations(range(3)))
    table = group_table(group)
    gens = group.index((1, 0, 2)), group.index((1, 2, 0))
    pattern, p, q = right_cosets(table, gens)
    pf, qf, u, _, _, _, uc, witnessed = establish(pattern, p, q)
    assert pf == qf == dipole(3) and u == dipole(1) and uc == (0,) * 5
    assert witnessed == 144
    a = (0, 0, 0, *gens)
    b = (0, *gens, 0, 0)
    pairs = [(evaluate_groups(pattern, table, a, w), evaluate_groups(pattern, table, b, w))
             for w in pattern.basis()]
    image = closure((0, 0), pairs, lambda x, y: tuple(table[i][j] for i, j in zip(x, y)))
    assert image == {(i, i) for i in range(6)}
    assert table[gens[0]][gens[1]] != table[gens[1]][gens[0]]
    print(f"S3 kernel: {len(pairs)} basis loops generate the six-point diagonal, with noncommuting lifts")


def semidirect_kernel():
    conjugation = (0, 2, 1)
    pattern, p, q = right_cosets(cyclic_table(3), (1,), (conjugation,))
    pf, qf, u, _, _, _, uc, witnessed = establish(pattern, p, q)
    assert pf == qf == dipole(3)
    assert u == dipole(2) and uc == (0, 0, 0, 1)
    assert witnessed == 36

    # This is the finite test C3 ⋊ C2, with the parity of the common generator.
    def multiply(a, b):
        n, parity = a
        m, other = b
        return (n + (-1) ** parity * m) % 3, (parity + other) % 2

    def read(path, values):
        value = (0, 0)
        for edge in path:
            a, b = values[(abs(edge) - 1) % pattern.degree]
            value = multiply(value, (a, b) if edge > 0 else (-(-1) ** b * a % 3, b))
        return value

    pr = ((0, 0), (0, 0), (1, 0), (0, 1))
    qr = ((0, 0), (1, 0), (0, 0), (0, 1))
    image_p = closure((0, 0), [read(w, pr) for w in pattern.basis()], multiply)
    assert len(image_p) == 6
    for w in pattern.basis():
        assert read(w, pr) == read(w, qr)
    # The private loop has order three in the kernel. Conjugating it by the
    # shared loop inverts its finite reading; the shared path survives the join.
    _, _, private = pattern.follow((1, 0, 2, 0))
    _, _, common = pattern.follow((3, 0))
    assert read(private, pr) == (1, 0) and read(common, pr) == (0, 1)
    assert read(common + private + inverse(common), pr) == (2, 0)

    # Impose one more finite reading: the free-coordinate exponent is even.
    table = []
    for state, parity in product(range(3), (0, 1)):
        table.append(tuple((2 * v + (parity ^ (a == 3)), b) for a, (v, b) in enumerate(pattern.table[state])))
    cover = Pattern(tuple(table))
    pf, qf, uf, pr_rows, qr_rows, ur, colors, witnessed = establish(cover, p, q)
    assert pf.size == qf.size == uf.size == 2
    assert pf.degree == qf.degree == 3 and uf.degree == 2
    assert pr_rows == qr_rows == ur == ((0, 1, 0, 1, 0, 1),) * 2
    assert colors == (0, 0, 0, 1) and witnessed == 72
    print("C3 ⋊ Z with inversion: six-element detecting quotient and a nontrivial conjugation check")
    print("  imposing common parity gives two folded states per side and a two-sheet join")


def twisted_positive_labels():
    identity = (0, 1, 2)
    source, p, q = right_cosets(cyclic_table(3), (1, 2), (identity, identity))
    transport = (0, 2, 1, 4, 3, 6, 5)
    pattern = Pattern(tuple(tuple((v, transport[b]) for v, b in row) for row in source.table))
    target = Pattern((((0, 0), (0, 2), (0, 1), (0, 4), (0, 3)),))
    pf, qf, u, _, _, _, colors, witnessed = establish(pattern, p, q, (target, target))
    assert pf == qf == target and witnessed == 36
    assert u == Pattern((((0, 0), (0, 2), (0, 1)),)) and colors == (0, 0, 0, 0, 0, 1, 2)
    print("Positive-end relabelling: two folded projections and the join retain the correct shared-color swap")


def matching_without(edges, excluded_left, excluded_right):
    choices = defaultdict(list)
    for edge in edges:
        u, v, _, _ = edge
        if u != excluded_left and v != excluded_right:
            choices[u].append(edge)
    result = {}

    def augment(u, seen):
        for edge in choices[u]:
            v = edge[1]
            if v in seen:
                continue
            seen.add(v)
            if v not in result or augment(result[v][0], seen):
                result[v] = edge
                return True
        return False

    assert all(augment(u, set()) for u in choices)
    return tuple(result.values())


def general_path_contrast():
    # The path-obstruction construction with presentation <x|x^2>.
    states = tuple(product((0, 1), repeat=4))
    original = tuple(edge for u in states for a in (0, 1) for edge in (
        (u, (a,) + u[:-1], a, u[-1]),
        (u, u[1:] + (a,), u[0], a),
    ))
    zero = (0, 0, 0, 0)
    added = [(zero, zero, a, a) for a in (0, 1)]
    u = zero
    relator = []
    labels = (1, 0, 1, 0)
    for i, a in enumerate(labels):
        v = tuple(reversed(labels[:i + 1])) + (0,) * (3 - i) if i < 3 else zero
        e = (u, v, a, 0) if i % 2 == 0 else (v, u, a, 0)
        relator.append(e)
        u = v
    added.extend(relator)
    edges = original + tuple(e for u, v, a, b in added
                             for e in ((u, v, a, b),) + matching_without(original, u, v))
    for side in (0, 1):
        for state in states:
            incident = [e for e in edges if e[side] == state]
            assert len(incident) == 10
            assert {e[2] for e in incident} == {e[3] for e in incident} == {0, 1}
    assert all((sum(u) + a + b - sum(v)) % 2 == 0 for u, v, a, b in edges)
    distributions = {tuple(sorted(Counter((a, b) for u, v, a, b in edges if u == state).items()))
                     for state in states}
    assert len(distributions) > 1
    assert [e[2] for e in relator] == list(labels) and all(e[3] == 0 for e in relator)
    assert sum((-1) ** i * e[2] for i, e in enumerate(relator)) == 2
    print(f"General path obstruction: {len(edges)} edges, shared section and x² relator, {len(distributions)} local joint histograms")


if __name__ == "__main__":
    cyclic_kernels()
    nonabelian_kernel()
    semidirect_kernel()
    twisted_positive_labels()
    general_path_contrast()
