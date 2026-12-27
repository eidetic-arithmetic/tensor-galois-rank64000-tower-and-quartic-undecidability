"""Finite permutation calculations for Tensor-Hasse.

An action is a tuple of synchronized generators, as in correspondences.py.
A prescription is a nonempty list of (global_actions, local_actions).
No enumeration of local fields is performed. Exact coset enumeration is
intended for small image groups only. All matrices use signed integers.
"""
from math import gcd
import correspondences as c


def row_data(inputs, target):
    """For each orbit V on the target return its stabilizer's gcd on inputs.

    For each orbit on the Cartesian product, division of its size by |V|
    gives a stabilizer orbit size. These calculations need no group table.
    """
    X = c.disjoint_sum([c.action(x) for x in inputs])
    Y = c.action(target)
    if len(X) != len(Y):
        raise ValueError("unsynchronized actions")
    return [(V, gcd(*(len(O)//len(V) for O in c.pairs(X,Y,range(len(X[0])),V))))
            for V in c.pieces(Y)]


def row_matrix(inputs, target):
    """Construct a row-only witness, or return None if some gcd exceeds one."""
    X = c.disjoint_sum([c.action(x) for x in inputs])
    Y = c.action(target)
    if len(X) != len(Y):
        raise ValueError("unsynchronized actions")
    out = [[0]*len(X[0]) for _ in Y[0]]
    for V in c.pieces(Y):
        orbits = c.pairs(X, Y, range(len(X[0])), V)
        g, coeff = c.bezout(len(O)//len(V) for O in orbits)
        if g != 1:
            return None
        for O, a in zip(orbits, coeff):
            for x, y in O:
                out[y][x] = a
    return out


def checked(data):
    lists = [(tuple(map(c.action,X)), tuple(map(c.action,U))) for X,U in data]
    if not lists:
        raise ValueError("need a nonempty prescription")
    shapes = {tuple(tuple(len(g[0]) for g in sets) for sets in site)
              for site in lists}
    if len(shapes) != 1:
        raise ValueError("each list of sizes must be common to the places")
    n, m = shapes.pop()
    if not (n or m):
        raise ValueError("empty input list")
    if any(len({len(x) for x in X+U}) != 1 for X,U in lists):
        raise ValueError("unsynchronized generators within a place")
    return lists, n, m


def local_generators(site, bound):
    """For each admissible transitive size up to bound, store one action."""
    X, U = site
    inputs = tuple(X)+tuple(U)
    gens = {}
    for Y in c.coset_types(inputs, bound):
        size = len(Y[0])
        if size not in gens and row_data(inputs, Y)[0][1] == 1:
            gens[size] = Y
    return gens


def coins(gens, d):
    """Return one nonnegative representation or None."""
    history = [None]*(d+1)
    history[0] = 0
    for i in range(1, d+1):
        for a in gens:
            if a <= i and history[i-a] is not None:
                history[i] = a
                break
    if history[d] is None:
        return None
    out = []
    while d:
        out.append(history[d])
        d -= history[d]
    return out


def local_test(data, d):
    """Return [(target, integral row matrix)] or None."""
    sites, n, m = checked(data)
    if d < 1:
        raise ValueError("degree must be positive")
    if d % gcd(*(n+m)):
        return None
    out = []
    for X,U in sites:
        gens = local_generators((X,U), d)
        rep = coins(gens, d)
        if rep is None:
            return None
        Y = c.disjoint_sum([gens[j] for j in rep])
        out.append((Y, row_matrix(X+U, Y)))
    return out


def global_test(data, d):
    """Return (shared margins including zeros, [(target, blocks)]) or None."""
    sites, n, m = checked(data)
    if d < 1 or not n:
        raise ValueError("need positive degree and at least one global input")
    candidates = {r+(0,)*len(m): [] for r in c.representatives(n,d)}
    for X,U in sites:
        if not candidates:
            return None
        passing = {}
        for Y in c.targets(X+U, d):
            if not candidates:
                break
            if any(g != 1 for _, g in row_data(X+U,Y)):
                continue
            for r in list(candidates):
                blocks = c.correspondence(X+U,Y,r)
                if blocks is not None:
                    passing[r] = candidates.pop(r)+[(Y,blocks)]
        candidates = passing
    return next(iter(candidates.items()), None)
