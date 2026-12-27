"""Exact finite checks of the marker, lamp, quotient, and reading formulas."""

from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product
from random import Random


P = 7
ELL = 3


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def add(a, b, modulus=P):
    return tuple((x + y) % modulus for x, y in zip(a, b))


class FiniteGroup:
    def __init__(self, permutations_list):
        self.elements = tuple(permutations_list)
        self.order = len(self.elements)
        index = {g: i for i, g in enumerate(self.elements)}
        self.table = tuple(tuple(index[compose(a, b)] for b in self.elements) for a in self.elements)
        self.inverse = tuple(row.index(0) for row in self.table)

    def mul(self, g, h):
        return self.table[g][h]


class Lamps:
    """The element (g,l) denotes g l, with the lamp written on the right."""

    def __init__(self, group):
        self.group = group
        self.zero = (0,) * group.order
        self.one = 0, self.zero
        self.z = 0, (1,) + self.zero[1:]

    def shift(self, g, lamp):
        return tuple(lamp[self.group.mul(self.group.inverse[g], j)] for j in range(self.group.order))

    def mul(self, a, b):
        g, l = a
        h, m = b
        return self.group.mul(g, h), add(self.shift(self.group.inverse[h], l), m, ELL)

    def inverse(self, value):
        g, lamp = value
        return self.group.inverse[g], self.shift(g, tuple(-x % ELL for x in lamp))

    def star(self, value):
        g, lamp = self.inverse(value)
        return g, tuple(-x % ELL for x in lamp)

    def tau(self, value):
        g, lamp = value
        return g, tuple(x * pow(2, -1, ELL) % ELL for x in lamp)

    def coset_key(self, triple):
        a, b, c = triple
        a, b = self.mul(a, self.inverse(c)), self.mul(b, self.inverse(c))
        return a[0], b[0], add(a[1], b[1], ELL)


def closure(identity, generators, multiply):
    visited = {identity}
    pending = deque(visited)
    while pending:
        a = pending.popleft()
        for b in generators:
            result = multiply(a, b)
            if result not in visited:
                visited.add(result)
                pending.append(result)
    return visited


def onehot_cosets():
    group = FiniteGroup(permutations(range(2)))
    lamp = Lamps(group)
    motions = tuple(product(range(group.order), product(range(ELL), repeat=group.order)))
    multiply_three = lambda a, b: tuple(lamp.mul(x, y) for x, y in zip(a, b))
    diag = ((1, lamp.zero),) * 3
    subgroup = closure((lamp.one,) * 3, (diag, (lamp.z,) * 3, (lamp.z, lamp.inverse(lamp.z), lamp.one)),
                       multiply_three)
    assert len(subgroup) == 162
    cosets = {}
    sizes = []
    for triple in product(motions, repeat=3):
        if triple in cosets:
            continue
        orbit = {multiply_three(triple, h) for h in subgroup}
        assert len({lamp.coset_key(point) for point in orbit}) == 1
        for point in orbit:
            cosets[point] = len(sizes)
        sizes.append(len(orbit))
    assert len(sizes) == len({lamp.coset_key(t) for t in cosets}) == 36
    index = {a: i for i, a in enumerate(motions)}
    pair = tuple(tuple(cosets[a, b, lamp.one] for b in motions) for a in motions)
    diagonal = tuple(cosets[lamp.tau(a), lamp.tau(a), lamp.one] for a in motions)
    wrong_diagonal = tuple(cosets[a, a, lamp.one] for a in motions)
    invert = tuple(index[lamp.star(a)] for a in motions)

    def equation(a, diagonal_entry):
        values = [0] * len(sizes)
        for i, x in a:
            values[diagonal_entry[i]] -= x
            for j, y in a:
                values[pair[i][j]] += x * y
        return all(x % P == 0 for x in values)

    roots = (1, 2, 4)
    objects = tuple(product(range(ELL), repeat=2))
    orbits = {(x, x[::-1]) if x != x[::-1] else (x,) for x in objects if x <= x[::-1]}
    answers = Counter()
    wrong = 0
    for orbit in sorted(orbits):
        arrows = tuple(product(range(2), orbit))
        # Convert the character idempotents into the ordinary lamp basis.
        expansions = [tuple((i, roots[-sum(x * y for x, y in zip(alpha, b)) % ELL] * pow(9, -1, P) % P)
                            for i, (h, b) in enumerate(motions) if h == g) for g, alpha in arrows]
        for weights in product(range(P), repeat=len(arrows)):
            raw = [0] * len(motions)
            left, right = Counter(), Counter()
            for weight, (g, alpha), expansion in zip(weights, arrows, expansions):
                if weight:
                    left[alpha] += 1
                    right[lamp.shift(g, alpha)] += 1
                for i, coefficient in expansion:
                    raw[i] += weight * coefficient
            a = tuple((i, x % P) for i, x in enumerate(raw) if x % P)
            a_star = tuple((invert[i], x) for i, x in a)
            is_binary = set(weights) <= {0, 1}
            source = is_binary and max(left.values(), default=0) <= 1
            target = is_binary and max(right.values(), default=0) <= 1
            assert equation(a, diagonal) == source
            assert equation(a_star, diagonal) == target
            wrong += (source and not equation(a, wrong_diagonal))
            answers["inputs"] += 1
            answers["bisections"] += source and target
            answers["source_only"] += source and not target
    assert answers["source_only"] and wrong
    print(f"Lamp ideal: {len(sizes)} actual cosets, {answers['inputs']} scalar inputs exhaust the individual orbits, {answers['bisections']} bisections")
    print(f"  target equation excludes {answers['source_only']} source-only inputs; omitting tau rejects {wrong} valid source tests")

    # Push from Q=C2 to Q=1 by adding the two lamp coordinates.
    survived = 0
    for alpha in objects:
        image = [0, 0, 0]
        for b in objects:
            image[sum(b) % ELL] += roots[-sum(x * y for x, y in zip(alpha, b)) % ELL] * pow(9, -1, P)
        expected = [roots[-alpha[0] * j % ELL] * pow(3, -1, P) % P for j in range(3)] if alpha[0] == alpha[1] else [0] * 3
        assert [x % P for x in image] == expected
        survived += bool(any(expected))
    print(f"  lamp quotient retains precisely {survived} of {len(objects)} character idempotents")


def noncommuting_cosets(group):
    rng = Random(644)
    lamp = Lamps(group)
    for _ in range(72):
        a, b, c, g = [(rng.randrange(group.order), tuple(rng.choices(range(ELL), k=group.order))) for _ in range(4)]
        v = tuple(rng.choices(range(ELL), k=group.order))
        anti = (0, v), (0, tuple(-x % ELL for x in v)), lamp.one
        moved = tuple(lamp.mul(lamp.mul(x, g), y) for x, y in zip((a, b, c), anti))
        assert lamp.coset_key((a, b, c)) == lamp.coset_key(moved)
    print("Noncommuting S3 motions: 72 actual diagonal/lamp moves preserve the normalized coset")


class Span:
    def __init__(self, prime=P):
        self.prime = prime
        self.rows = {}

    def remainder(self, vector):
        p = self.prime
        result = {i: x % p for i, x in vector.items() if x % p}
        while result:
            i = min(result)
            if i not in self.rows:
                break
            n = result[i]
            for j, y in self.rows[i].items():
                value = (result.get(j, 0) - n * y) % p
                if value:
                    result[j] = value
                else:
                    result.pop(j, None)
        return result

    def add(self, vector):
        vector = self.remainder(vector)
        if vector:
            i = min(vector)
            a = pow(vector[i], -1, self.prime)
            self.rows[i] = {j: a * x % self.prime for j, x in vector.items()}


def three_copy_fold():
    slots = tuple(combinations(range(3), 2))
    identity_elements = []
    for a in product(range(3), repeat=6):
        single, mixed = a[:3], a[3:]
        deletions = [tuple(x for i, x in enumerate(single) if i != missing)
                     + tuple(x for (i, j), x in zip(slots, mixed) if missing not in (i, j))
                     for missing in range(3)]
        if all(not any(d) for d in deletions):
            identity_elements.append(a)
    assert identity_elements == [(0,) * 6]

    def inverse_word(word):
        return tuple(-a for a in reversed(word))

    def commutator(a, b):
        return a + b + inverse_word(a) + inverse_word(b)

    def reduce_word(word):
        result = []
        for x in word:
            if result and result[-1] == -x:
                result.pop()
            else:
                result.append(x)
        return tuple(result)

    # Copies contain 1/2, 3/4 and 5/6; 7 is an unmarked letter.
    triple = commutator(commutator((1,), (4,)), (7, 5, -7))
    for i in range(3):
        assert not reduce_word(a for a in triple if (abs(a) - 1) // 2 != i)
    folded = reduce_word((1 if a > 0 else -1) * (7 if abs(a) == 7 else (abs(a) - 1) % 2 + 1) for a in triple)
    assert folded
    print("Three-copy fold: exhausts 729 class-two coordinates and folds an explicit nontrivial triple commutator")


def marker_arithmetic(group):
    n = group.order
    unit = (0,) * n
    zero = (0,) * (n * n)
    basis = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    tensors = tuple(tuple(int(i == j) for j in range(n * n)) for i in range(n * n))

    def outer(a, b):
        return tuple(x * y % P for x, y in product(a, b))

    def neg(a):
        return tuple(-x % P for x in a)

    def multiply(a, b):
        x, y, z = a
        h, k, l = b
        return add(x, h), add(y, k), add(add(z, l), outer(x, k))

    def invert(a):
        x, y, z = a
        return neg(x), neg(y), add(neg(z), outer(x, y))

    def bracket(a, b):
        return multiply(multiply(multiply(a, b), invert(a)), invert(b))

    def transform(g, word):
        a, b, c = word
        ix = [group.mul(group.inverse[g], h) for h in range(n)]
        return tuple(a[i] for i in ix), tuple(b[i] for i in ix), tuple(c[i * n + j] for i, j in product(ix, repeat=2))

    def marker_words(g, h, uc=0, vc=0):
        u = transform(g, transform(uc, (basis[0], unit, zero)))
        v = transform(h, transform(vc, (unit, basis[0], zero)))
        return bracket(u, v)

    elements = group.elements
    s, t = elements.index((1, 0, 2)), elements.index((0, 2, 1))
    r = group.mul(s, t)
    assert r != group.mul(t, s)
    for g, h in product(range(n), repeat=2):
        assert marker_words(g, h) == (unit, unit, tensors[g * n + h])
        assert marker_words(g, h, s, s)[2] == tensors[group.mul(g, s) * n + group.mul(h, s)]
        assert marker_words(g, h, r, 0)[2] == tensors[group.mul(g, r) * n + h]

    rng = Random(6442)
    for _ in range(96):
        a, b = (tuple(rng.choices(range(P), k=n)) for _ in (0, 1))
        z = tuple(rng.choices(range(P), k=n * n))
        x, y = (a, unit, z), (unit, b, z)
        assert bracket(x, y) == (unit, unit, outer(a, b))
        raised = unit, unit, zero
        for _ in range(P):
            raised = multiply(raised, (a, b, z))
        assert raised == (unit, unit, zero)
        assert bracket(bracket(x, y), (a, b, z)) == (unit, unit, zero)

    diagonal = Span()
    for g, h, a in product(range(n), range(n), (s, t)):
        before = g * n + h
        after = group.mul(g, a) * n + group.mul(h, a)
        diagonal.add({before: -1, after: 1})
        assert group.mul(g, group.inverse[h]) == group.mul(group.mul(g, a), group.inverse[group.mul(h, a)])
    assert len(diagonal.rows) == 30

    def relator_span(relators):
        span = Span()
        for row in diagonal.rows.values():
            span.add(row)
        for g, h, a in product(range(n), range(n), relators):
            if a != 0:
                span.add({g * n + h: -1, group.mul(g, a) * n + h: 1})
        return span

    commutators = {group.mul(group.mul(group.mul(a, b), group.inverse[a]), group.inverse[b])
                   for a, b in product(range(n), repeat=2)}
    assert len(relator_span((r,)).rows) == len(relator_span(commutators).rows) == 34
    assert len(relator_span((s,)).rows) == 35
    print("Markers over S3: 36 separating tensor brackets, 96 bilinear/p-power replays, diagonal/relator ranks 30, 34 and 35")

    def group_product(a, b, star=False):
        result = [0] * n
        for g, h in product(range(n), repeat=2):
            j = group.mul(g, group.inverse[h] if star else h)
            result[j] = (result[j] + a[g] * b[h]) % P
        return tuple(result)

    def equation(a, b, z):
        uv = bracket((a, unit, zero), (unit, b, zero))[2]
        zv = bracket((z, unit, zero), (unit, basis[0], zero))[2]
        return {i: (x - y) % P for i, (x, y) in enumerate(zip(uv, zv)) if x != y}

    relator = relator_span((r,))
    rejects = 0
    for i, j, k, l in product(range(4), repeat=4):
        a = tuple(i * x + j * y for x, y in zip(basis[0], basis[s]))
        b = tuple(k * x + l * y for x, y in zip(basis[t], basis[r]))
        z = group_product(a, b, star=True)
        wrong = group_product(a, b)
        assert not diagonal.remainder(equation(a, b, z))
        assert bool(diagonal.remainder(equation(a, b, wrong))) == (z != wrong)
        rejects += z != wrong
        relator_perturbation = add(z, add(basis[r], neg(basis[0])))
        assert diagonal.remainder(equation(a, b, relator_perturbation))
        assert not relator.remainder(equation(a, b, relator_perturbation))
    print(f"Marker product: 256 xy* checks; {rejects} reject ordinary xy, and all detect the relator before quotienting")

    # Finite noncommuting instance of the graph-of-f map: f is the inner
    # conjugation of S3 by r. The left ideal is computed with tensor symbols.
    graph = Span()
    f = tuple(group.mul(group.mul(r, g), group.inverse[r]) for g in range(n))
    for g, h, a in product(range(n), range(n), (s, t)):
        before, after = g * n + h, group.mul(g, a) * n + group.mul(h, f[a])
        graph.add({before: -1, after: 1})
    assert len(graph.rows) == n * n - n
    hits = 0
    for g, h in product(range(n), repeat=2):
        pos = g * n
        neg_pos = group.inverse[h]
        delta = Counter()
        delta[pos] += 1
        delta[neg_pos] -= 1
        assert (not graph.remainder(delta)) == (f[g] == h)
        hits += f[g] == h
    assert hits == n
    print("Elementary graph-of-map reading: all 36 pairs agree exactly with inner conjugation")


class ActionAlgebra:
    def __init__(self, group, prime):
        self.group = group
        self.prime = prime
        self.arrows = tuple(product(range(2), range(2), range(group.order), range(3)))
        self.index = {a: i for i, a in enumerate(self.arrows)}
        self.ends = tuple(((source, x), (target, group.elements[g][x])) for source, target, g, x in self.arrows)
        self.table = tuple(tuple(self.compose(a, b) for b in self.arrows) for a in self.arrows)

    def compose(self, a, b):
        sa, ta, g, x = a
        sb, tb, h, y = b
        if sa != tb or x != self.group.elements[h][y]:
            return None
        return self.index[sb, ta, self.group.mul(g, h), y]

    def product(self, a, b):
        result = Counter()
        for i, x in a.items():
            for j, y in b.items():
                k = self.table[i][j]
                if k is not None:
                    result[k] += x * y
        return {i: x % self.prime for i, x in result.items() if x % self.prime}

    def star(self, a):
        return {self.index[t, s, self.group.inverse[g], self.group.elements[g][x]]: value
                for i, value in a.items() for s, t, g, x in (self.arrows[i],)}

    def difference(self, a, b):
        result = Counter(a)
        result.subtract(b)
        return {i: x % self.prime for i, x in result.items() if x % self.prime}

    def one(self, side, x):
        return self.index[side, side, 0, x]

    def ideal(self, relations):
        result = Span(self.prime)
        for r in relations:
            for i in range(len(self.arrows)):
                left = self.product({i: 1}, r)
                if left:
                    for j in range(len(self.arrows)):
                        result.add(self.product(left, {j: 1}))
        return result


def quotient_charts(group):
    # A binary equivariant transition. Matching one uses rho and identifies
    # the two sides; matching two then acts by rho in the identified positions.
    rho = (1, 2, 0)
    hminus = (1, 0, 2)
    hplus = compose(compose(inverse(rho), hminus), rho)
    assert compose(hminus, rho) != compose(rho, hminus)
    prime, ell = 103, 17
    assert (prime - 1) % (2 * ell) == 0
    algebra = ActionAlgebra(group, prime)
    positions = tuple(permutations(range(2)))
    labels = {label: e for e, label in enumerate(product(positions, positions, product(range(2), repeat=2)))}
    assert len(labels) == 16 < ell
    roots = ((0, 0), (1, 0), (0, 1))
    for bad in (False, True):
        local = tuple(((0, 1), (1, 0) if bad and x == 0 else (0, 1), roots[x]) for x in range(3))
        alpha = [tuple(labels[local[inverse(q)[x]]] for q in group.elements) for x in range(3)]
        for g, x in product(range(group.order), range(3)):
            assert alpha[group.elements[g][x]] == tuple(alpha[x][group.mul(group.inverse[g], q)] for q in range(group.order))
        assert len(set(alpha)) == 3

        u = [{algebra.one(side, x): 1 for side, x in product(range(2), range(3))},
             {algebra.index[side, side, group.elements.index(h), x]: 1
              for side, h in enumerate((hminus, hplus)) for x in range(3)}]
        t = defaultdict(dict)
        for x, r in product(range(3), range(2)):
            g = group.elements.index(rho) if r else 0
            target = group.elements[g][x]
            t[local[x][0][r], local[target][1][r]][algebra.index[0, 1, g, x]] = 1
        c = [{algebra.one(side, x): 1 for side, x in product(range(2), range(3)) if local[x][2][side] == d}
             for d in range(2)]
        f = Counter()
        for tags in c:
            f.update(algebra.product(algebra.product(algebra.product(tags, algebra.star(u[1])), tags), u[1]))
        assert f == {algebra.one(side, x): 1 for side, h in enumerate((hminus, hplus)) for x in range(3) if x == h[x]}
        relations = [algebra.difference(algebra.product(u[h], u[k]), u[h ^ k]) for h, k in product(range(2), repeat=2)]
        relations += [algebra.difference(algebra.product(u[1], t[a, b]), algebra.product(t[1 - a, 1 - b], u[1]))
                      for a, b in product(range(2), repeat=2)]
        relations.append(algebra.difference(algebra.product(u[1], f), f))
        span = algebra.ideal(relations)
        assert len(span.rows) == (72 if bad else 36)
        if bad:
            assert all(not span.remainder({i: 1}) for i in range(len(algebra.arrows)))
            continue
        by_ends = defaultdict(list)
        for i, endpoints in enumerate(algebra.ends):
            by_ends[endpoints].append(i)
            assert span.remainder({i: 1})
        assert len(by_ends) == 36 and all(len(a) == 2 for a in by_ends.values())
        for a, b in by_ends.values():
            assert not span.remainder({a: 1, b: -1})
        objects = tuple(product(range(2), range(3)))
        bisections = 0
        for count in range(7):
            for domain, image in product(combinations(objects, count), repeat=2):
                for targets in permutations(image):
                    lift = [by_ends[x, y][0] for x, y in zip(domain, targets)]
                    assert {algebra.ends[i][0] for i in lift} == set(domain)
                    assert {algebra.ends[i][1] for i in lift} == set(image)
                    bisections += 1
    print(f"Chart ideal with S3 motion: 72 arrows become a six-object pair groupoid; {bisections} bisections lifted")
    print("  corrupting one local label kills the full orbit; the good chart's tag test matches actual fixed points")


def elementary_obstruction_model(group):
    """The left/right regular-action witness in the two-reading construction."""
    identity = tuple(range(group.order))
    left = [tuple(group.mul(g, x) for x in range(group.order)) for g in range(group.order)]
    right = [tuple(group.mul(x, group.inverse[g]) for x in range(group.order)) for g in range(group.order)]
    assert all(compose(l, r) == compose(r, l) for l, r in product(left, right))
    assert all(compose(l, r)[0] == 0 for l, r in zip(left, right))
    lamp = frozenset({0})
    for g, translation in enumerate(left):
        # In C2^Q, the commutator with the lamp at 1 is a symmetric difference.
        commutator = lamp ^ {translation[x] for x in lamp}
        assert commutator == (frozenset() if g == 0 else frozenset({0, g}))
    s = group.elements.index((1, 0, 2))
    r = group.elements.index((1, 2, 0))
    assert compose(left[s], left[s]) == identity
    assert compose(compose(left[r], left[r]), left[r]) == identity
    assert compose(compose(compose(left[s], left[r]), inverse(left[s])), left[r]) == identity

    motions = (left[s], left[r], right[s], right[r])
    words = ((s, 1), (r, -1), (s, -1), (r, 1))
    path = tuple(left[g] if sign > 0 else inverse(left[g]) for g, sign in words)
    conjugator = identity
    for a in path:
        conjugator = compose(conjugator, a)
    for c in motions:
        current = c
        for (g, sign), a in reversed(tuple(zip(words, path))):
            previous = current
            current = compose(compose(a, current), inverse(a))
            if sign < 0:
                assert compose(compose(left[g], current), inverse(left[g])) == previous
            else:
                assert current == compose(compose(left[g], previous), inverse(left[g]))
        assert current == compose(compose(conjugator, c), inverse(conjugator))
    print("Elementary obstruction model: all 36 left/right motions commute and five nonidentity motions move the lamp")


if __name__ == "__main__":
    onehot_cosets()
    s3 = FiniteGroup(permutations(range(3)))
    noncommuting_cosets(s3)
    three_copy_fold()
    marker_arithmetic(s3)
    quotient_charts(s3)
    elementary_obstruction_model(s3)
