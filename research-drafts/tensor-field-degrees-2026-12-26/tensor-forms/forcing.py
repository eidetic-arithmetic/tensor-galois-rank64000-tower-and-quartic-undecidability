"""Uniform margins for arbitrary solvable permutation actions.

Constructive proof of Tensor-Forcing, Theorem 2.2. The output is a Counter
of rows. The group acts by permuting columns, preserving the copy number
of each equal row. This avoids expanding repeated rows. Distinct rows may
still be exponential. All arithmetic uses Python integers.
"""
from collections import Counter, deque
from itertools import product
from math import gcd

from correspondences import action, bezout, pieces, primes


def supported(n, k):
    """Part of n supported on primes of k."""
    out = 1
    while (g := gcd(n, k)) != 1:
        n //= g
        out *= g
    return out


def force(index, degrees):
    """Forced powers and the gcd of all forced degrees at the given index."""
    if index < 1 or not degrees or any(n < 1 or n % index for n in degrees):
        raise ValueError("supply positive degrees divisible by the index")
    ks = [supported(n, index) for n in degrees]
    return tuple(k ** (n // k) for k, n in zip(ks, degrees)), gcd(*ks)


def blocks(X):
    """Smallest nontrivial block system on a transitive input.

    Close a pair under all permutations by merging equivalent points.
    Each successful merge propagates only the generator images of the pair.
    """
    n = len(X[0])
    best = None
    for i in range(1, n):
        link = list(range(n))

        def root(a):
            while a != link[a]:
                link[a] = link[link[a]]
                a = link[a]
            return a

        todo = [(0, i)]
        for a, b in todo:
            p, q = root(a), root(b)
            if p != q:
                link[p] = q
                todo.extend((g[a], g[b]) for g in X)
        by_root = {}
        for a in range(n):
            by_root.setdefault(root(a), []).append(a)
        if best is None or len(by_root) > len(best):
            best = list(by_root.values())
        if len(best[0]) == 2:
            break
    index = {v: i for i, U in enumerate(best) for v in U}
    quotient = tuple(tuple(index[g[U[0]]] for U in best) for g in X)
    return best, quotient


def scale(rows, factor, copies):
    return Counter({tuple(factor*a for a in R): mult*copies
                    for R, mult in rows.items()})


def transitive(X, r, x):
    """Lemma 2.1 on an already checked transitive input."""
    if r == 1:
        return Counter(tuple(int(i == j) for i in range(x)) for j in range(x))
    if x == 1:
        return Counter({(1,)*r: 1})
    v = supported(r, x)
    if v > 1:
        h = r // v
        return scale(transitive(X, h, v*x), v, x**r // (v*x)**h)
    parts, Q = blocks(X)
    t = len(parts[0])
    if r % t == 0:
        top = transitive(Q, r//t, x)
        factor = x**(r-r//t)
        where = {a: i for i, U in enumerate(parts) for a in U}
        return Counter({tuple(R[where[j]] for j in range(r*x)): factor*c
                        for R, c in top.items()})
    if x % t:
        raise ValueError("incompatible primitive degree for a solvable action")
    out = Counter()
    for R, c in transitive(Q, r, x//t).items():
        for choice in product(*(U for U, z in zip(parts, R) if z)):
            row = [0]*(r*x)
            for j in choice:
                row[j] = 1
            out[tuple(row)] += c
    return out

def positive_sum(v, z):
    """Write z as a sum involving every v_i, in the range of the proof."""
    counts = [1]*len(v)
    z -= sum(v)
    u = min(v)
    parents = {0: None}
    todo = deque([0])
    while (z % u) not in parents:
        current = todo.popleft()
        for i, a in enumerate(v):
            child = (current + a) % u
            if child not in parents:
                parents[child] = current, i
                todo.append(child)
    while z % u:
        _, i = parents[z % u]
        counts[i] += 1
        z -= v[i]
    assert z >= 0
    counts[v.index(u)] += z // u
    return counts


def padding(k, m, sizes):
    """Plan the intermediate-gcd step using only the orbit sizes.

    Return the residue blocks (orbit, selection size, copies), the number
    of rows before padding and the count of copies of each identity.
    """
    G = gcd(*sizes)
    B = gcd(k, G)
    t = G // B
    if not (1 < B < k and sum(sizes) == k*m and gcd(k, m) == 1):
        raise ValueError("not an intermediate-gcd partition")
    v = [n//G for n in sizes]
    d = k**m
    D = 0
    parts = []
    for q in primes(t):
        r = supported(t, q)
        x, i = min((n//r, i) for i, n in enumerate(sizes) if (n//r) % q)
        cost = x**r
        copies = d*pow(cost, -1, r) % r
        D += copies*cost
        parts.append((i, r, copies))
    z, rem = divmod(d-D, B**2*t)
    assert rem == 0 and z > 0
    counts = positive_sum(v, z)
    assert all(c > 0 for c in counts) and sum(c*a for c, a in zip(counts, v)) == z
    return parts, D, [B*c for c in counts]


def restrict(X, U):
    ix = {v: j for j, v in enumerate(U)}
    return tuple(tuple(ix[g[j]] for j in U) for g in X)


def uniform(gens, k):
    """Theorem 2.2. Return an invariant multiset of integral rows.

    The action must be solvable, and k must divide its degree. No full
    group enumeration or solvability decision is done here.
    """
    X = action(gens)
    n = len(X[0])
    if k < 1 or n % k:
        raise ValueError("k must be a positive divisor of the degree")
    m = n // k
    d = k**m
    if m == 1:
        return Counter(tuple(int(i == j) for j in range(k)) for i in range(k))
    v = supported(m, k)
    if v > 1:
        return scale(uniform(X, k*v), v, d // (k*v)**(m//v))
    orbs = pieces(X)
    sizes = [len(U) for U in orbs]
    G, h = bezout(sizes)
    B = gcd(k, G)
    t = G // B
    addr = {x: (i, j) for i, U in enumerate(orbs) for j, x in enumerate(U)}
    labels = [addr[j] for j in range(n)]
    rows = Counter()
    if B == 1:
        R = tuple(h[i]*(m//G) for i, _ in labels)
        rows[R] += d-1
        rows[tuple(d//k - (d-1)*a for a in R)] += 1
        return rows
    if B == k:
        blocks_here = [transitive(restrict(X, U), len(U)//k, k) for U in orbs]
        for R in product(*(C.items() for C in blocks_here)):
            c = 1
            for _, a in R:
                c *= a
            rows[tuple(R[i][0][j] for i, j in labels)] += c
        return rows

    # Use the proof's residue blocks, do one correction on each orbit,
    # then clear all denominators at once. Work with t times the entries.
    blocks_here, D, counts = padding(k, m, sizes)
    deficit = [d//k - c*m for c in counts]
    for i, r, copies in blocks_here:
        x = sizes[i] // r
        deficit[i] -= copies*(m//r)*x**(r-1)
        R = transitive(restrict(X, orbs[i]), r, x)
        for row, mult in R.items():
            rows[tuple((m//r)*t*row[j] if u == i else 0
                       for u, j in labels)] += copies*mult
    assert sum(rows.values()) == D and all(a % B == 0 for a in deficit)
    for i, U in enumerate(orbs):
        correction = [h[i]*(deficit[j]//B) for j, _ in labels]
        for x in U:
            base = tuple(m*t if j == x else 0 for j in range(n))
            rows[base] += counts[i]-1
            rows[tuple(a+b for a, b in zip(base, correction))] += 1
    _, (a, b) = bezout((t, k))
    out = Counter()
    for R, c in rows.items():
        out[tuple(a*z+b for z in R)] += c
    return out


def verify(gens, k, rows):
    """Independently check sizes, integrality, margins and equivariance."""
    X = action(gens)
    n = len(X[0])
    m = n // k
    if n != k*m or sum(rows.values()) != k**m:
        return False
    cols = [0]*n
    for R, c in rows.items():
        if type(c) is not int or c < 0 or len(R) != n or sum(R) != m:
            return False
        if any(type(a) is not int for a in R):
            return False
        if any(rows.get(tuple(R[j] for j in g), 0) != c for g in X):
            return False
        for j, a in enumerate(R):
            cols[j] += c*a
    return cols == [k**(m-1)]*n
