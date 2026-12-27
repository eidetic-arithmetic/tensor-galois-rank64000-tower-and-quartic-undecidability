"""Exact coordinatewise positivity for Laurent modules and kernels.

A row is a dictionary {(column, exponent_tuple): integer coefficient}.
Column indices are zero based.  Every *required* polynomial coordinate
must be nonzero, with nonnegative coefficients.  Negative exponents are
allowed.  A common shift clears them in a homogeneous system.

See positive-modules.tex for the argument from Dong's local-global
theorem, including the integer-direction reduction. This is a reference
algorithm, with no complexity or degree cutoffs. Requires z3-solver and sympy.
"""

from collections import defaultdict, deque
from fractions import Fraction
from math import gcd, lcm
from operator import index

import z3


def _add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b) if x)


def _dimensions(columns, variables):
    k, n = index(columns), index(variables)
    if k < 0 or n < 0:
        raise ValueError("dimensions must be nonnegative")
    return k, n


def _read(rows, k, n):
    data = []
    for row in rows:
        f = {}
        for (col, exp), coeff in row.items():
            i, a, c = index(col), tuple(map(index, exp)), index(coeff)
            if not 0 <= i < k or len(a) != n:
                raise ValueError("invalid column or exponent dimension")
            if c:
                f[i, a] = c
        if f:
            data.append(f)
    return data


def _primitive(f):
    """Integral coefficients, primitive up to a unit rational multiple."""
    den = lcm(*(c.denominator for c in f.values()))
    num = {t: int(c * den) for t, c in f.items() if c}
    if not num:
        return {}
    g = gcd(*num.values())
    if num[min(num)] < 0:
        g = -g
    return {t: c // g for t, c in num.items()}


def _clear(f):
    """Divide a nonzero Laurent vector by its componentwise common monomial."""
    shift = tuple(map(min, zip(*(a for i, a in f))))
    return {(i, _sub(a, shift)): c for (i, a), c in f.items()}


def _canonical(rows):
    keys = {tuple(sorted(_primitive(_clear(f)).items())) for f in rows if f}
    return tuple(sorted(keys))


def _divides(l, t):
    return l[0] == t[0] and all(x <= y for x, y in zip(l[1], t[1]))


def _axpy(f, s, a, g):
    for (i, b), q in g.items():
        t = i, _add(a, b)
        c = f.get(t, 0) + s * q
        if c:
            f[t] = c
        else:
            f.pop(t, None)


def _normal_form(h, basis, order):
    # Basis records are pairs of a leading term and a monic vector.
    f, r = h.copy(), {}
    while f:
        t = max(f, key=order)
        for l, g in basis:
            if _divides(l, t):
                _axpy(f, -f[t], _sub(t[1], l[1]), g)
                break
        else:
            r[t] = f.pop(t)
    return r


def _groebner(rows, order):
    """Reduced module basis over Q. Only same-position pairs contribute."""
    basis, pairs = [], deque()

    def insert(h):
        r = _normal_form(h, basis, order)
        if not r:
            return
        l = max(r, key=order)
        for j, (m, _) in enumerate(basis):
            if m[0] == l[0]:
                pairs.append((j, len(basis)))
        basis.append((l, {t: Fraction(c, r[l]) for t, c in r.items()}))

    for row in rows:
        insert(row)
    while pairs:
        i, j = pairs.popleft()
        (l, f), (m, g) = basis[i], basis[j]
        h = tuple(map(max, l[1], m[1]))
        s = {}
        _axpy(s, 1, _sub(h, l[1]), f)
        _axpy(s, -1, _sub(h, m[1]), g)
        insert(s)

    minimal = [(l, f) for l, f in basis
               if all(l == m or not _divides(m, l) for m, _ in basis)]
    return [_primitive(_normal_form(f, minimal[:i] + minimal[i+1:], order))
            for i, (_, f) in enumerate(minimal)]


def _syzygies(rows, k, n):
    """Project from the graph module by eliminating the last coordinates."""
    basis = [{(i, (0,) * n): 1} for i in range(k)]
    for j, row in enumerate(rows):
        for (i, a), c in _clear(row).items():
            basis[i][j + k, a] = c

    def order(term):
        i, a = term
        return (i >= k, sum(a), i, a)
    return [f for f in _groebner(basis, order) if all(i < k for i, _ in f)]


def _rank_columns(vectors):
    """Positions on which the exponent span projects injectively."""
    echelon = {}
    for vec in vectors:
        a = list(map(Fraction, vec))
        for i, b in echelon.items():
            if a[i]:
                a = [x - a[i] * y for x, y in zip(a, b)]
        pivot = next((i for i, x in enumerate(a) if x), None)
        if pivot is not None:
            echelon[pivot] = [x / a[pivot] for x in a]
    return sorted(echelon)


def _shrink(rows, k, n):
    """Change frames along a spanning forest of the generator-position graph."""
    links = defaultdict(list)
    for j, f in enumerate(rows):
        for i, a in f:
            links[i].append((k+j, a))
            links[k+j].append((i, tuple(-x for x in a)))
    shift = {}
    for root in range(k):
        if root not in shift:
            shift[root] = (0,) * n
            queue = [root]
            while queue:
                u = queue.pop()
                for v, diff in links[u]:
                    if v not in shift:
                        shift[v] = _add(shift[u], diff)
                        queue.append(v)
    adjusted = [{(i, _sub(_add(a, shift[i]), shift[k+j])): c
                 for (i, a), c in f.items()} for j, f in enumerate(rows)]
    keep = _rank_columns(a for f in adjusted for _, a in f)
    exps = sorted({a for f in adjusted for _, a in f})
    image = {a: tuple(a[t] for t in keep) for a in exps}
    # Rational changes of coordinates on the supported exponent lattice
    # preserve positivity. Remove large powers introduced by substitutions
    # until the only degrees left are those of the relations themselves.
    def cost(values):
        m = [abs(u) for a in values for u in a]
        return max(m, default=0), sum(m)

    if cost(image.values())[0] > 4:
        from sympy import Matrix
        basis, pivots = Matrix(list(image.values())).T.rref()
        if len(pivots) != len(keep):
            raise ArithmeticError("inconsistent exponent rank")
        column = {}
        factors = [lcm(*(int(c.q) for c in row)) for row in basis.tolist()]
        for j, a in enumerate(exps):
            column[a] = tuple(int(q*basis[i, j]) for i, q in enumerate(factors))
        if cost(column.values()) < cost(image.values()):
            image = column
    return [{(i, image[a]): c for (i, a), c in f.items()}
            for f in adjusted], len(keep)


def _satisfiable(solver):
    status = solver.check()
    if status == z3.unknown:
        raise RuntimeError("no answer from the exact solver: " + solver.reason_unknown())
    return status == z3.sat


def _local_real(rows, k, n):
    """Theorem of alternatives at every positive point, as existential NRA."""
    X = [z3.Real(f"x{i}") for i in range(n)]
    y = [z3.Real(f"y{i}") for i in range(k)]
    solver = z3.SolverFor("QF_NRA" if n else "QF_LRA")
    solver.add([x > 0 for x in X])
    solver.add([b >= 0 for b in y])
    solver.add(z3.Sum(y) == 1)
    for f in rows:
        terms = []
        for (i, a), c in _clear(f).items():
            u = y[i] * c
            for x, b in zip(X, a):
                if b:
                    u = u * (x if b == 1 else x**b)
            terms.append(u)
        solver.add(z3.Sum(terms) == 0)
    return not _satisfiable(solver)


def _homogenize(rows):
    out = []
    for row in rows:
        f = _clear(row)
        degree = max(sum(a) for _, a in f)
        out.append({(i, a + (degree-sum(a),)): c for (i, a), c in f.items()})
    return out


def _cell(data, v, shift):
    """A shifted initial module and a relatively open cone giving it.

    Each condition is (a,i,j,c), imposing a.v + shift_i - shift_j > 0
    if c = 1 and >= 0 otherwise. Equalities are entered both ways.
    """
    w = tuple(v) + (0,)

    def weight(term):
        i, a = term
        return _dot(a, w) + shift[i]

    def order(term):
        i, a = term
        return sum(a), weight(term), i, a

    initial, conditions = [], set()
    for g in _groebner(data, order):
        i, p = first = max(g, key=order)
        h, lead = weight(first), {}
        for (j, q), c in g.items():
            lower = weight((j, q)) < h
            if not lower:
                lead[j, q[:-1]] = c
            if (j, q) != first:
                conditions.add((_sub(p[:-1], q[:-1]), i, j, int(lower)))
                if not lower:
                    conditions.add((_sub(q[:-1], p[:-1]), j, i, 0))
        initial.append(lead)
    return tuple(sorted(conditions)), initial


def _projection(conditions, X, k):
    """Eliminate integer position shifts by shortest paths, retaining X."""
    # A zero-length edge from a common source to each vertex initializes
    # distance 0. If there is no negative cycle, k-1 passes are enough.
    edges, tests = [], []
    for a, i, j, c in conditions:
        b = _dot(a, X) - c
        if i == j:
            tests.append(b >= 0)
        else:
            edges.append((i, j, b))
    dist = [0] * k
    for _ in range(k-1):
        nxt = dist[:]
        for i, j, b in edges:
            val = dist[i] + b
            nxt[j] = z3.If(val < nxt[j], val, nxt[j])
        dist = nxt
    tests.extend(dist[j] <= dist[i] + b for i, j, b in edges)
    return z3.simplify(z3.And(*tests))


def _integral_point(solver, variables):
    pt = solver.model()
    return tuple(pt.eval(x, model_completion=True).as_long() for x in variables)


def _at_infinity(rows, k, n, cache, trace):
    data = _homogenize(rows)
    X = [z3.Int(f"v{i}") for i in range(n)]
    R = [z3.Int(f"r{i}") for i in range(k)]
    directions = z3.SolverFor("QF_LIA")
    directions.add(z3.Or(*(x != 0 for x in X)))
    rejected = []
    while _satisfiable(directions):
        v = _integral_point(directions, X)
        shifts = z3.SolverFor("QF_LIA")
        shifts.add(R[0] == 0)

        def reject(cell):
            shifts.add(z3.Or(*(_dot(a, v) + R[i] - R[j] < c for a, i, j, c in cell)))

        for cell in rejected:
            reject(cell)
        while _satisfiable(shifts):
            r = _integral_point(shifts, R)
            cell, initial = _cell(data, v, r)
            generators, dim = _shrink(initial, k, n)
            if dim >= n:
                raise ArithmeticError("a nonzero weight did not lower the exponent rank")
            success = _test(generators, k, dim, cache, trace)
            if trace is not None:
                trace.append(("cell", n, v, r, dim, success))
            if success:
                directions.add(z3.Not(_projection(cell, X, k)))
                break
            reject(cell)
            rejected.append(cell)
        else:
            if trace is not None:
                trace.append(("missing direction", n, v))
            return False
    return True


def _test(rows, k, n, cache, trace):
    if not k:
        return True
    if len({i for f in rows for i, a in f}) != k:
        return False
    # Independent sets of positions can be solved in separate modules.
    links = defaultdict(set)
    for j, f in enumerate(rows):
        for i, a in f:
            links[i].add(k+j)
            links[k+j].add(i)
    unseen, parts = set(range(k)), []
    while unseen:
        root = unseen.pop()
        seen, queue = {root}, [root]
        while queue:
            t = queue.pop()
            queue.extend(links[t] - seen)
            seen.update(links[t])
        unseen.difference_update(seen)
        parts.append(seen)
    if len(parts) > 1:
        for component in parts:
            pos = {i: j for j, i in enumerate(sorted(i for i in component if i < k))}
            block = [{(pos[i], a): c for (i, a), c in rows[t-k].items()}
                     for t in sorted(component) if t >= k]
            if not _test(block, len(pos), n, cache, trace):
                return False
        return True

    shrunk, dimension = _shrink(rows, k, n)
    key = k, dimension, _canonical(shrunk)
    if key in cache:
        return cache[key]
    basis = [dict(f) for f in key[2]]
    if not _local_real(basis, k, dimension):
        if trace is not None:
            trace.append(("real obstruction", dimension, k))
        result = False
    elif dimension <= 1:
        result = True
    else:
        result = _at_infinity(basis, k, dimension, cache, trace)
    cache[key] = result
    return result


def positive_module(generators, columns, variables, *, trace=None):
    """Does the row span contain a vector strictly supported on all coordinates?

    All its coefficients must be nonnegative. A list supplied as trace
    records the initial cells visited (in the successively reduced bases).
    """
    k, n = _dimensions(columns, variables)
    return _test(_read(generators, k, n), k, n, {}, trace)


def positive_kernel(rows, columns, variables, *, trace=None):
    """Decide whether a Laurent matrix kills a positive polynomial column.

    Positive means nonnegative coefficients and no identically zero
    coordinate. All exponents and coefficients are integers. Passing
    fewer columns after deleting prescribed zeros tests exact support.
    """
    k, n = _dimensions(columns, variables)
    matrix = _read(rows, k, n)
    if not matrix:
        return True
    if not n:
        # At a point the homogeneous equations can be solved without syzygies.
        x = [z3.Real(f"x{i}") for i in range(k)]
        s = z3.SolverFor("QF_LRA")
        s.add([v >= 1 for v in x])
        for row in matrix:
            s.add(z3.Sum([c*x[i] for (i, a), c in row.items()]) == 0)
        return _satisfiable(s)
    return _test(_syzygies(matrix, k, n), k, n, {}, trace)
