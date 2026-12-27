"""Integral correspondences on finite actions, Tensor-Connected §§1 and 5.

Each action is a nonempty sequence of zero-based permutations. Use the same
ordered group generators across sets, with identity permutations as needed.
The group can be any finite group. The explicit coset search is for small
joint images. This module needs only Python's standard library.
"""
from itertools import product
from math import gcd, lcm
from collections import deque


def bezout(values):
    """Return gcd and coefficients for a nonempty sequence of integers."""
    d, coeff = 0, []
    for b in values:
        a, u, v, w, z = d, 1, 0, 0, 1
        while b:
            q = a // b
            a, b, u, v, w, z = b, a - q*b, v, u - q*v, z, w - q*z
        sign = -1 if a < 0 else 1
        coeff = [sign*u*c for c in coeff] + [sign*w]
        d = abs(a)
    return d, coeff


def primes(n):
    t = 2
    while t*t <= n:
        if n % t == 0:
            yield t
            while n % t == 0:
                n //= t
        t += 1
    if n > 1:
        yield n


def vp(x, p):
    assert x > 0 and p >= 2
    a = 0
    while x % p == 0:
        a += 1
        x //= p
    return a


def action(gens):
    g = tuple(tuple(s) for s in gens)
    if not g or not g[0] or any(sorted(s) != list(range(len(g[0]))) for s in g):
        raise ValueError("expected generators on a nonempty common alphabet")
    return g


def trivial(n, k=1):
    return (tuple(range(n)),)*k


def orbits(vertices, moves):
    """Orbits under a tuple of permutations, each given as a function."""
    unseen = set(vertices)
    while unseen:
        todo = [min(unseen)]
        unseen.remove(todo[0])
        for v in todo:
            for f in moves:
                w = f(v)
                if w in unseen:
                    unseen.remove(w)
                    todo.append(w)
        yield tuple(sorted(todo))


def pieces(g):
    return tuple(orbits(range(len(g[0])), [s.__getitem__ for s in g]))


def pairs(X, Y, U, V):
    return tuple(orbits(product(U, V),
                        [lambda z, a=a, b=b: (a[z[0]], b[z[1]])
                         for a, b in zip(X, Y)]))


def tree_flow(balances, edges, p):
    """Flows with labels as divisors over Z_(p), or None by a failed cut."""
    adjacency = [[] for _ in balances]
    parent = list(range(len(balances)))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for i in sorted(range(len(edges)), key=lambda i: vp(edges[i][2], p)):
        a, b, _ = edges[i]
        x, y = root(a), root(b)
        if x != y:
            parent[y] = x
            adjacency[a].append((b, i))
            adjacency[b].append((a, i))
    path = [(0, -1, None)]
    for x, par, _ in path:
        path.extend((y, x, i) for y, i in adjacency[x] if y != par)
    assert len(path) == len(balances)
    flow = [0]*len(edges)
    totals = list(balances)
    for x, par, i in reversed(path[1:]):
        a, b, label = edges[i]
        f = totals[x] if a == x else -totals[x]
        if f % (p**vp(label, p)):
            return None
        flow[i] = f
        totals[par] += totals[x]
    assert totals[0] == 0
    return flow


def integral_flow(balances, edges):
    """Combine local trees into a signed integral flow on a connected graph."""
    if sum(balances):
        return None
    labels = [e[2] for e in edges]
    data = []
    for p in list(primes(lcm(*labels))) or [2]:
        flow = tree_flow(balances, edges, p)
        if flow is None:
            return None
        # Clear the denominator after dividing each flow by the edge label.
        scale = lcm(*(c//gcd(c, f) for c, f in zip(labels, flow)))
        data.append((scale, flow))
    den, coefficients = bezout([a for a, f in data])
    assert den == 1
    return [sum(c*a*f[i] for c, (a, f) in zip(coefficients, data))
            for i in range(len(edges))]


def correspondence(Xs, Y, r, row_sum=1):
    """Construct the integer matrices of (2), or return None.

    The optional constant row_sum also handles intermediate selection matrices.
    """
    xs = tuple(map(action, Xs))
    Y = action(Y)
    if not xs or len(r) != len(xs) or any(len(x) != len(Y) for x in xs):
        raise ValueError("expected synchronized generators and column sums")
    if not all(type(x) is int for x in (*r, row_sum)):
        raise ValueError("margins must be integral")
    left = [(i, U) for i, X in enumerate(xs) for U in pieces(X)]
    right = pieces(Y)
    balances = [len(U)*r[i] for i, U in left] + [-row_sum*len(V) for V in right]
    if sum(balances):
        return None
    edges, blocks = [], []
    for j, (i, U) in enumerate(left):
        for k, V in enumerate(right):
            orbs = pairs(xs[i], Y, U, V)
            label, coeff = bezout(map(len, orbs))
            edges.append((j, len(left)+k, label))
            blocks.append((i, orbs, coeff))
    flow = integral_flow(balances, edges)
    if flow is None:
        return None
    matrices = [[[0]*len(X[0]) for _ in Y[0]] for X in xs]
    for f, (_, _, c), (i, orbs, coeff) in zip(flow, edges, blocks):
        assert f % c == 0
        for O, z in zip(orbs, coeff):
            for x, y in O:
                matrices[i][y][x] = z*(f//c)
    return matrices


def representatives(n, d):
    """All coefficient vectors modulo d with a chosen exact lift of (1)."""
    if d < 1 or not n or min(n) < 1:
        raise ValueError("degrees must be positive")
    g, u = bezout(n)
    if d % g:
        return
    for t in product(range(d), repeat=len(n)):
        diff = d - sum(a*b for a, b in zip(n, t))
        if diff % (g*d) == 0:
            yield tuple(a + diff//g*b for a, b in zip(t, u))


def disjoint_sum(actions):
    if not actions or len(set(map(len, actions))) != 1:
        raise ValueError("expected synchronized actions")
    out = [[] for _ in actions[0]]
    for X in actions:
        base = len(out[0])
        for row, s in zip(out, X):
            row.extend(base+i for i in s)
    return tuple(map(tuple, out))


def coset_types(Xs, bound):
    """All transitive joint-image actions up to isomorphism and size bound.

    Multiplication tables and subgroup growth are intentionally exhaustive.
    """
    X = disjoint_sum([action(g) for g in Xs])
    unit = tuple(range(len(X[0])))
    def compose(a, b):
        return tuple(a[i] for i in b)

    elements, index = [unit], {unit: 0}
    for g in elements:
        for h in X:
            t = compose(g, h)
            if t not in index:
                index[t] = len(elements)
                elements.append(t)
    m = len(elements)
    table = [[index[compose(g, h)] for h in elements] for g in elements]
    inverse = [r.index(0) for r in table]
    groups = {frozenset([0])}
    todo = deque([(frozenset([0]), ())])
    while todo:
        H, gens = todo.popleft()
        if m <= bound*len(H):
            ids, reps = {}, []
            for t in range(m):
                if t not in ids:
                    for h in H:
                        ids[table[t][h]] = len(reps)
                    reps.append(t)
            yield tuple(tuple(ids[table[index[x]][t]] for t in reps) for x in X)
        unused = set(range(m)) - H
        while unused:
            a = min(unused)
            unused.difference_update(table[h][a] for h in H)
            K, stack = set(H), list(H)
            new_gens = gens+(a,)
            while stack:
                row = table[stack.pop()]
                for g in new_gens:
                    if row[g] not in K:
                        K.add(row[g])
                        stack.append(row[g])
            K = frozenset(K)
            if K not in groups:
                for t in range(m):
                    groups.add(frozenset(table[table[t][k]][inverse[t]] for k in K))
                todo.append((K, new_gens))


def targets(Xs, d):
    """All possible target actions up to the kernel-orbit reduction."""
    kinds = list(coset_types(Xs, d))

    def lists(size, i, previous):
        if not size:
            yield disjoint_sum(previous)
            return
        for j in range(i, len(kinds)):
            if len(kinds[j][0]) <= size:
                yield from lists(size-len(kinds[j][0]), j, previous+[kinds[j]])
    yield from lists(d, 0, [])


def solve(prescription, d):
    """Return (common r, [(Y_v, matrices_v), ...]) or None.

    A prescription is an iterable of local lists of positive actions X_i.
    The search is exact and exponential. Use only on small joint groups.
    """
    data = [tuple(map(action, Xs)) for Xs in prescription]
    if not data:
        raise ValueError("supply at least one local list")
    sizes = tuple(len(g[0]) for g in data[0])
    if any(tuple(len(g[0]) for g in site) != sizes for site in data):
        raise ValueError("the positive degrees must be common to all places")
    candidates = {r: [] for r in representatives(sizes, d)}
    for Xs in data:
        passing = {}
        if not candidates:
            return None
        for Y in targets(Xs, d):
            for r in list(candidates):
                matrices = correspondence(Xs, Y, r)
                if matrices is not None:
                    passing[r] = candidates.pop(r)+[(Y, matrices)]
            if not candidates:
                break
        candidates = passing
    return next(iter(candidates.items()), None)
