"""Small component-join and ternary-line replays for pattern path lifting."""

from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations, product
from math import lcm

from check_pattern_kernels import Pattern, fold, inverse, join, join_equivalences, project_path, reduce_word
from loop_replays import Schreier, congruent, magnus


def swap_pattern(size):
    return Pattern(tuple(tuple((a, x) for a in range(size)) for x in range(size)))


def read_labels(pattern, vertices):
    result = []
    for i, (u, v) in enumerate(zip(vertices, vertices[1:])):
        end, _, edge = pattern.step(i % 2, u, v)
        assert end == v
        result.append(edge)
    return tuple(result)


def endpoints(pattern, e):
    i, a = divmod(abs(e) - 1, pattern.degree)
    j, _ = pattern.table[i][a]
    return ((0, i), (1, j)) if e > 0 else ((1, j), (0, i))


def walk(pattern, start, path):
    for e in path:
        u, v = endpoints(pattern, e)
        assert u == start
        start = v
    return start


def component_read(pattern, target, mapping, path):
    return project_path(pattern, target, (mapping, mapping), mapping, path)


def split_at_survivors(path, projected):
    keep = []
    for i, e in enumerate(projected):
        if keep and projected[keep[-1]] == -e:
            keep.pop()
        else:
            keep.append(i)
    result = []
    previous = 0
    for i in keep:
        result.append((path[previous:i], (path[i],)))
        previous = i + 1
    result.append((path[previous:], ()))
    return result


def close_lift(pattern, target, mapping, start, projection):
    """Lift a null walk by pairing each backtracking step with its inverse."""
    stack = []
    actual = []
    here = start
    for e in projection:
        if stack and stack[-1][0] == -e:
            previous = -stack.pop()[1]
            here = walk(pattern, here, (previous,))
            actual.append(previous)
        else:
            side, vertex = here
            candidates = [pattern.step(side, vertex, a)[2] for a in range(pattern.degree)]
            chosen = next(c for c in candidates if component_read(pattern, target, mapping, (c,)) == (e,))
            stack.append((e, chosen))
            here = walk(pattern, here, (chosen,))
            actual.append(chosen)
    assert not stack and here == start
    return tuple(actual)


def pair_paths(a, b, p, q, diagram, x, y, initial=(0, 0)):
    """Lift a compatible pair to the actual fixed triple with a chosen child digit."""
    z = swap_pattern(len(set(p)))
    px, qy = component_read(a, z, p, x), component_read(b, z, q, y)
    assert reduce_word(px) == reduce_word(qy)
    dx, dy = split_at_survivors(x, px), split_at_survivors(y, qy)
    ax, by = (0, initial[0]), (0, initial[1])
    path = []
    states = {state: i for i, state in enumerate(diagram)}

    def pair(a_path, b_path):
        nonlocal ax, by
        assert len(a_path) == len(b_path)
        for e, f in zip(a_path, b_path):
            before = states[ax[1], by[1], 0]
            side = ax[0]
            ax, by = walk(a, ax, (e,)), walk(b, by, (f,))
            after = states[ax[1], by[1], 0]
            _, _, edge = swap_pattern_cached(len(diagram)).step(side, before, after)
            path.append(edge)

    for (left_gap, left_edge), (right_gap, right_edge) in zip(dx, dy):
        pair(left_gap, close_lift(b, z, q, by, component_read(a, z, p, left_gap)))
        pair(close_lift(a, z, p, ax, component_read(b, z, q, right_gap)), right_gap)
        pair(left_edge, right_edge)
    triple = swap_pattern_cached(len(diagram))
    mappings = tuple(tuple(v[i] for v in diagram) for i in (0, 1))
    assert reduce_word(component_read(triple, a, mappings[0], tuple(path))) == x
    assert reduce_word(component_read(triple, b, mappings[1], tuple(path))) == y
    assert walk(triple, (0, states[initial[0], initial[1], 0]), tuple(path)) == (ax[0], states[ax[1], by[1], 0])
    return tuple(path)


swap_pattern_cached = cache(swap_pattern)


def finite_cover(pattern, values):
    table = []
    for u, s in product(range(pattern.size), (0, 1)):
        table.append(tuple((2 * v + (s ^ values[u * pattern.degree + a + 1]), b)
                           for a, (v, b) in enumerate(pattern.table[u])))
    return Pattern(tuple(table))


def five_sites():
    # Index a facet by the omitted site. At the three triples shared with
    # facet 0 use a binary child digit, fixed by C2 precisely at matching
    # component values. All other digits are singletons. The premise is
    # the equivariant swap of the P factors on P × P, so fixed edges are
    # exactly pairs of fixed variable and coefficient labels.
    cuts = ((0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2))
    other = ((0, 0, 1, 2), (0, 1, 1, 2, 2), (0, 0, 1, 1, 2, 2))
    sizes = (4, 4, 5, 6, 2)
    facets = tuple(swap_pattern_cached(n) for n in sizes)
    old_graph_edges = [join_equivalences(p, q) for p, q in combinations(cuts, 2)]
    assert len(set(old_graph_edges)) == 3 and all(len(set(p)) == 2 for p in old_graph_edges)
    details = {}
    for i, j in combinations(range(5), 2):
        if i == 0 and j <= 3:
            p, q = cuts[j - 1], other[j - 1]
            letters = tuple((x, y, d) for x, y, d in product(range(sizes[i]), range(sizes[j]), (0, 1)) if p[x] == q[y])
        else:
            p, q = (0,) * sizes[i], (0,) * sizes[j]
            letters = tuple((x, y, 0) for x, y in product(range(sizes[i]), range(sizes[j])))
        a = tuple(e[0] for e in letters)
        b = tuple(e[1] for e in letters)
        comp = join_equivalences(a, b)
        assert comp == tuple(p[x] for x, _, _ in letters)
        assert tuple(p[x] for x, _, _ in letters) == tuple(q[y] for _, y, _ in letters)
        assert len(set(a)) == sizes[i] and len(set(b)) == sizes[j]
        details[i, j] = p, q, letters
    assert [len(set(p)) for p, _, _ in details.values()].count(3) == 3

    # Actual simultaneous path family from all-zero fixed labels. These paths
    # have opposite side endpoints as in the tensor matching criterion.
    central = (0, 0, 1, 2, 3, 3, 0, 0)
    paths = [read_labels(facets[0], central)]
    for j in range(1, 5):
        p, q, _ = details[0, j]
        section = tuple(q.index(c) for c in sorted(set(q)))
        vertices = tuple(section[p[x]] for x in central)
        paths.append(reduce_word(read_labels(facets[j], vertices)))
    witnesses = []
    for (i, j), (p, q, letters) in details.items():
        witnesses.append(pair_paths(facets[i], facets[j], p, q, letters, paths[i], paths[j]))
    assert len(witnesses) == 10

    # The full projections are both constant on these loops, but the
    # component projection of the left loop is a genuine four-edge cycle.
    p, q, letters = details[0, 1]
    a, b = facets[:2]
    mismatch = read_labels(a, (0, 0, 2, 2, 0))
    assert reduce_word(component_read(a, swap_pattern_cached(3), p, mismatch))
    assert not reduce_word(component_read(a, swap_pattern_cached(1), (0,) * a.size, mismatch))

    # Both sides have two actual letters in component 0. This loop has
    # trivial join image and a nonzero signed return at one actual edge.
    return_loop = read_labels(a, (0, 0, 1, 1, 0))
    flagged = abs(return_loop[0])
    correct = pair_paths(a, b, p, q, letters, return_loop, ())
    triple = swap_pattern_cached(len(letters))
    ps, qs = tuple(tuple(z[i] for z in letters) for i in (0, 1))
    values = {}
    for u, row in enumerate(triple.table):
        for label, (v, _) in enumerate(row):
            ep = ps[u] * a.degree + ps[v] + 1
            eq = qs[u] * b.degree + qs[v] + 1
            values[u * triple.degree + label + 1] = (int(ep == flagged) + int(eq == flagged)) % 2
    assert sum(values[abs(e)] for e in correct) % 2 == 1
    covered = finite_cover(triple, values)
    p_fold, p_rows, _ = fold(covered, a, (tuple(z for z in ps for _ in range(2)),) * 2, ps)
    q_fold, q_rows, _ = fold(covered, b, (tuple(z for z in qs for _ in range(2)),) * 2, qs)
    joined, _, joined_letters = join(covered, p_rows, q_rows, ps, qs)
    assert p_fold == a and q_fold == b and joined == swap_pattern_cached(3)
    assert joined_letters == tuple(p[x] for x, _, _ in letters)

    # On this cover a lift with opposite return on the other facet is closed.
    repaired = pair_paths(a, b, p, q, letters, return_loop, read_labels(b, (0, 0, 1, 1, 0)))
    assert sum(values[abs(e)] for e in repaired) % 2 == 0
    print("Five-site factor swap: three disconnected fixed pair graphs with three components each")
    print("  central ternary cuts give three different binary joins and defeat the older maximum-degree-one test")
    print(f"  actual fixed facet paths of lengths {tuple(map(len, paths))} and ten simultaneous triple lifts")
    print("  omitting components admits a false pair; omitting the finite return admits another despite unchanged folds")


BASE_COLORS = (0, 0, 1, 1, 1, 0)
PERIOD = len(BASE_COLORS)
CUTS = frozenset(j for j in range(PERIOD) if BASE_COLORS[j] != 1 - BASE_COLORS[(j + 1) % PERIOD])
ID = (0, 1, 2)


def mul_perm(a, b):
    return tuple(a[x] for x in b)


class LinePattern:
    """The finite pattern over one six-edge binary cycle."""

    def __init__(self, edges):
        self.edges = tuple(edges)
        self.flags = {}
        states = set()
        for i, (u, v, a, b) in enumerate(self.edges, 1):
            assert v[0] == (u[0] + 1) % PERIOD
            assert a[0] == BASE_COLORS[u[0]] and b[0] == 1 - BASE_COLORS[v[0]]
            assert (u, 1, a) not in self.flags and (v, -1, b) not in self.flags
            self.flags[u, 1, a] = v, b, i
            self.flags[v, -1, b] = u, a, -i
            states.update((u, v))
        self.states = tuple(sorted(states))
        self.letters = tuple(sorted({a for _, _, a in self.flags}))
        for u, a in product(self.states, self.letters):
            assert (u, 1, a) in self.flags or (u, -1, a) in self.flags
        self.voltages = {1: (1, 0, 2), 2: (1, 2, 0)}

    def step(self, vertex, direction, letter):
        return self.flags[vertex, direction, letter]

    def ends(self, e):
        u, v, a, b = self.edges[abs(e) - 1]
        return (u, v, a, b) if e > 0 else (v, u, b, a)

    def follow(self, vertex, level, path):
        assert vertex[0] == level % PERIOD
        for e in path:
            u, v, _, _ = self.ends(e)
            assert u == vertex
            vertex = v
            level += 1 if e > 0 else -1
        return vertex, level

    def value(self, path):
        out = ID
        for e in path:
            g = self.voltages.get(abs(e), ID)
            out = mul_perm(out, g if e > 0 else tuple(g.index(i) for i in range(3)))
        return out

    def round(self, vertex, direction, registers):
        inputs = tuple(a[0] for a in registers)
        emitted = {0: deque(), 1: deque()}
        path = []
        for a in registers:
            vertex, b, e = self.step(vertex, direction, a)
            path.append(e)
            emitted[b[0]].append(b)
        output = tuple(emitted[k].popleft() for k in inputs)
        return (vertex, output), tuple(path)

    def order(self):
        whole = 1
        nontrivial_state, nontrivial_value = 0, 0
        for level, direction in product(range(PERIOD), (1, -1)):
            colors = tuple(BASE_COLORS[(level + direction * j) % PERIOD] if direction == 1
                           else 1 - BASE_COLORS[(level + direction * j) % PERIOD] for j in range(PERIOD))
            regs = tuple(product(*(tuple(a for a in self.letters if a[0] == c) for c in colors)))
            data = tuple(product((v for v in self.states if v[0] == level), regs))
            transitions = {state: self.round(state[0], direction, state[1]) for state in data}
            assert {value for value, _ in transitions.values()} == set(data)
            seen = set()
            for state in data:
                if state in seen:
                    continue
                trail = state
                length, voltage = 0, ID
                while trail not in seen:
                    seen.add(trail)
                    nxt, word = transitions[trail]
                    nontrivial_state += nxt[0] != trail[0]
                    nontrivial_value += self.value(word) != ID
                    voltage = mul_perm(voltage, self.value(word))
                    trail = nxt
                    length += 1
                assert trail == state
                power, count = voltage, 1
                while power != ID:
                    power = mul_perm(power, voltage)
                    count += 1
                whole = lcm(whole, length * count)
        return whole, nontrivial_state, nontrivial_value

    @cache
    def full_turn(self, vertex, direction, data, n):
        start = vertex
        colors = tuple(BASE_COLORS[(vertex[0] + direction * j) % PERIOD] if direction == 1
                       else 1 - BASE_COLORS[(vertex[0] + direction * j) % PERIOD] for j in range(PERIOD))
        registers = tuple(data[c] for c in colors)
        path = []
        for _ in range(n // PERIOD):
            (vertex, registers), steps = self.round(vertex, direction, registers)
            path.extend(steps)
        assert vertex == start and self.value(path) == ID
        return tuple(path)


def mixed_label_patterns():
    counts = (2, 4, 4, 2, 1, 1)
    sizes = (2, 1)
    edges = []
    for j in range(PERIOD):
        k = (j + 1) % PERIOD
        a, b = BASE_COLORS[j], 1 - BASE_COLORS[k]
        left = tuple(product(((j, u) for u in range(counts[j])), ((a, x) for x in range(sizes[a]))))
        right = tuple(product(((k, u) for u in range(counts[k])), ((b, x) for x in range(sizes[b]))))
        assert len(left) == len(right)
        edges.extend((u, v, x, y) for (u, x), (v, y) in zip(left, right))
    original = LinePattern(edges)
    reflect_state = lambda v: (-v[0] % PERIOD, v[1])
    reflect_color = lambda a: (1 - a[0], a[1])
    reflected = LinePattern((reflect_state(v), reflect_state(u), reflect_color(b), reflect_color(a))
                            for u, v, a, b in original.edges)
    combined = []
    first, second = [], []
    for i, (u, v, a, b) in enumerate(original.edges, 1):
        for j, (w, z, c, d) in enumerate(reflected.edges, 1):
            if u[0] != w[0]:
                continue
            left = u[0], (u[1], w[1])
            right = v[0], (v[1], z[1])
            assert a[0] == c[0] and b[0] == d[0]
            combined.append((left, right, (a[0], a[1], c[1]), (b[0], b[1], d[1])))
            first.append(i)
            second.append(j)
    # Use the connected component of the indicated initial lift.
    start = (0, (0, 0))
    reached = {start}
    while True:
        enlarged = reached | {v for a, b, _, _ in combined for u, v in ((a, b), (b, a)) if u in reached}
        if enlarged == reached:
            break
        reached = enlarged
    kept = tuple(i for i, (u, _, _, _) in enumerate(combined) if u in reached)
    x = LinePattern(combined[i] for i in kept)
    assert len(x.letters) == 4 and len(original.letters) == len(reflected.letters) == 3
    assert len(set(first[i] for i in kept)) == len(original.edges)
    assert len(set(second[i] for i in kept)) == len(reflected.edges)
    return x, original, reflected, tuple(first[i] for i in kept), tuple(second[i] for i in kept)


def fold_levels(n):
    period = 4 * n

    def endpoint(level):
        j = (level + period // 2) % period - period // 2
        if j == 0 or j == -period // 2:
            return 0
        sign = 1 if j > 0 else -1
        k = abs(j)
        start = k
        while (start - 1) % PERIOD not in CUTS:
            start -= 1
        return sign * (k - n * (start // n))

    def direction(j):
        residue = j % period
        reflected = (-j - 1) % period
        assert residue != reflected
        return 1 if residue < reflected else -1

    for j in range(-period, period):
        assert endpoint(j) % n == j % n
        assert endpoint(-j) == -endpoint(j)
        if j % PERIOD not in CUTS:
            assert endpoint(j + 1) == endpoint(j) + 1
        else:
            assert direction(j) == -direction(-j - 1)
    return endpoint, direction


def fold_line(graph, level, path, n, mapping, direction):
    @cache
    def forward(j, e):
        u, v, a, b = graph.ends(e)
        sign = 1 if e > 0 else -1
        assert j % PERIOD == u[0]
        offset = mapping(j + sign) - (mapping(j) + sign)
        if offset == 0:
            return (e,)
        assert offset % n == 0 and a[0] != b[0]
        data = (a, b) if a[0] == 0 else (b, a)
        # Each full turn returns to v in the finite graph, even after the
        # voltage cover is imposed.
        return (e,) + graph.full_turn(v, 1 if offset > 0 else -1, data, n) * (abs(offset) // n)

    output = []
    for e in path:
        sign = 1 if e > 0 else -1
        other = level + sign
        cut = min(level, other)
        if cut % PERIOD in CUTS and direction(cut) != sign:
            output.extend(inverse(forward(other, -e)))
        else:
            output.extend(forward(level, e))
        level = other
    return reduce_word(output)


def map_edges(path, edge_map):
    return tuple(edge_map[abs(e) - 1] if e > 0 else -edge_map[abs(e) - 1] for e in path)


def path_commutator(a, b):
    return reduce_word(a + b + inverse(a) + inverse(b))


def window_basis(graph, start, bound):
    """An independent tree basis for a connected finite window of the line."""
    stars = {}
    for (u, d, _), (v, _, e) in graph.flags.items():
        stars.setdefault(u, []).append((d, v, e))
    routes = {(start, 0): ()}
    pending = deque(routes)
    tree = set()
    while pending:
        vertex, level = pending.popleft()
        for d, v, e in stars[vertex]:
            end = v, level + d
            if abs(level + d) <= bound and end not in routes:
                tree.add((min(level, level + d), abs(e)))
                routes[end] = routes[vertex, level] + (e,)
                pending.append(end)
    basis = []
    for (vertex, level), route in routes.items():
        for d, v, e in stars[vertex]:
            if d == 1 and (v, level + 1) in routes and (level, e) not in tree:
                basis.append(route + (e,) + inverse(routes[v, level + 1]))
    return tree, basis


def schreier_window(path, tree):
    level = 0
    word = []
    for e in path:
        sign = 1 if e > 0 else -1
        key = min(level, level + sign), abs(e)
        if key not in tree:
            word.append((key, sign))
        level += sign
    assert level == 0
    return tuple(word)


def whole_turns():
    x, t, reflected, px, py = mixed_label_patterns()
    ordinary = [g.order() for g in (x, t, reflected)]
    n = PERIOD * lcm(*(order for order, _, _ in ordinary))
    assert all(states and values for _, states, values in ordinary)
    endpoint, direction = fold_levels(n)
    tests = Counter()

    def asymmetric(level):
        # This is individually a legal periodic folding: -N is an isolated
        # interval between two cuts. It fails to respect the reflection return.
        return endpoint(level) + (n if level % (4 * n) == 3 * n else 0)

    def check(graph, start, level, path, folded):
        end, last = graph.follow(start, level, path)
        assert graph.follow(start, endpoint(level), folded) == (end, endpoint(last))
        assert graph.value(path) == graph.value(folded)
        assert fold_line(graph, last, inverse(path), n, endpoint, direction) == inverse(folded)

    for level in range(n - PERIOD, n + PERIOD):
        start_states = [u for u in x.states if u[0] == level % PERIOD]
        for vertex, sign in product(start_states, (-1, 1)):
            candidates = [e for (v, d, _), (_, _, e) in x.flags.items() if v == vertex and d == sign]
            for edge in candidates:
                actual = (edge,)
                result = fold_line(x, level, actual, n, endpoint, direction)
                check(x, vertex, level, actual, result)
                tests["turned"] += len(result) != 1
                for target, edge_map, state_index in ((t, px, 0), (reflected, py, 1)):
                    incoming = map_edges(actual, edge_map)
                    outgoing = fold_line(target, level, incoming, n, endpoint, direction)
                    assert map_edges(result, edge_map) == outgoing
                    check(target, (vertex[0], vertex[1][state_index]), level, incoming, outgoing)
                    tests["natural"] += 1
                incoming = map_edges(actual, px)
                reflected_in = tuple(-e for e in incoming)
                folded = fold_line(t, level, incoming, n, endpoint, direction)
                reflected_out = fold_line(reflected, -level, reflected_in, n, endpoint, direction)
                assert tuple(-e for e in folded) == reflected_out
                bad = fold_line(t, level, incoming, n, asymmetric, direction)
                reflected_bad = fold_line(reflected, -level, reflected_in, n, asymmetric, direction)
                tests["bad return"] += tuple(-e for e in bad) != reflected_bad
    assert tests["bad return"] > 0 and tests["turned"] > 0

    # Check a path from level zero that actually leaves the central interval
    # and crosses the cut at N, then turns back through an inverse edge.
    vertex = x.states[0]
    assert vertex[0] == 0
    path = []
    end = vertex
    for _ in range(n + 2):
        end, _, e = next(value for (u, d, _), value in x.flags.items() if u == end and d == 1)
        path.append(e)
    path = tuple(path)
    folded = fold_line(x, 0, path, n, endpoint, direction)
    check(x, vertex, 0, path, folded)
    assert fold_line(x, 0, path + inverse(path), n, endpoint, direction) == ()

    _, loops = window_basis(x, vertex, 4)
    assert len(loops) >= 2
    tree, _ = window_basis(x, vertex, 2 * n + PERIOD)
    depth_two = path_commutator(*loops[:2])
    depth_three = path_commutator(depth_two, loops[0])
    for d, loop in enumerate((depth_two, depth_three), 2):
        first = fold_line(x, 0, loop + path, n, endpoint, direction)
        difference = reduce_word(first + inverse(folded))
        assert difference == fold_line(x, 0, loop, n, endpoint, direction)
        lifted = schreier_window(difference, tree)
        assert magnus(lifted, d - 1) == {(): 1}
        assert magnus(lifted, d) != {(): 1}

    print(f"Binary turns across unequal labels: common period {n} retains S3 readings on three patterns")
    print(f"  {tests['natural']} naturality checks, {tests['turned']} corrected edges, {tests['bad return']} failures for asymmetric rounding")
    print("  a long path from level zero retains its finite reading, and reversing it cancels the entire folded path")
    print("  independent finite-window Magnus readings detect sharp gamma_2 and gamma_3 differences of nonloops")


def keep_a_ternary_projection():
    p = {1: 1, 2: 1, 3: 2, 4: 3}
    colors = ({1: 1, 2: 1, 3: 2, 4: 2}, {1: 1, 2: 1, 3: 1, 4: 2})
    kernels = tuple(Schreier(c) for c in colors)
    k = (1, -2)
    inside_n1, inside_n2 = (3, -4), (1, -3)

    def iterated_commutator(h):
        result = k
        for _ in range(4):
            result = path_commutator(result, h)
        return result

    a, b = iterated_commutator(inside_n2), iterated_commutator(inside_n1)
    t = (3, -4)
    u, v = reduce_word(a + t), reduce_word(b + t)
    pair = reduce_word(u + inverse(v))
    # Killing reference letter 4 reads the free basis of the edge-difference group.
    marked = tuple((abs(e), 1 if e > 0 else -1) for e in pair if abs(e) != 4)
    assert magnus(marked, 4) == {(): 1}
    assert magnus(marked, 5) != {(): 1}
    assert not congruent(u, t, 2, kernels[0]) and not congruent(v, t, 2, kernels[1])
    glued = reduce_word(a + b + t)
    assert congruent(glued, u, 2, kernels[0]) and congruent(glued, v, 2, kernels[1])

    def projection(word):
        return reduce_word(p[abs(e)] if e > 0 else -p[abs(e)] for e in word)

    assert projection(glued) == projection(u) == projection(v) == projection(t)
    print("Two unrelated binary cuts: a sharp gamma_5 discrepancy glues at gamma_2 with the ternary projection fixed")


if __name__ == "__main__":
    five_sites()
    whole_turns()
    keep_a_ternary_projection()
