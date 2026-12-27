"""Independent exact checks of the positive Laurent module algorithm."""
from itertools import product
from random import Random

import sympy as sp
import z3

from positive_laurent import (
    _cell, _homogenize, _projection, _syzygies, positive_kernel, positive_module,
)


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def check_univariate():
    x = sp.Symbol("x")
    checks = 0
    for coefficients in product(range(-2, 3), repeat=3):
        if coefficients == (0, 0, 0):
            continue
        f = { (0, (j-1,)): c for j, c in enumerate(coefficients) if c }
        p = sp.Poly(sum(c*x**j for j, c in enumerate(coefficients)), x)
        # A nonzero nonnegative multiple exists exactly in the absence
        # of a positive root. Remove any root at zero before Sturm counting.
        while not p.nth(0):
            p = p.exquo(sp.Poly(x, x))
        ok = p.count_roots(0, sp.oo) == 0
        require(positive_module([f], 1, 1) == ok, ("univariate", f))
        # The other coordinate of the equation fixes which sign we need.
        row = {**f, (1, (5,)): -1}
        ok = ok and p.eval(1) > 0
        require(positive_kernel([row], 2, 1) == ok, ("univariate kernel", row))
        checks += 2
    print(f"Sturm root and orientation tests: {checks} univariate ideals and kernels.")


def bounded_solution(rows, columns, n, width):
    """Independent coefficient search in a finite box by rational linear feasibility."""
    xs = list(product(range(width + 1), repeat=n))
    y = {(i, a): z3.Real(f"u_{i}_{a}") for i in range(columns) for a in xs}
    s = z3.SolverFor("QF_LRA")
    s.add([t >= 0 for t in y.values()])
    for i in range(columns):
        s.add(z3.Sum([y[i, a] for a in xs]) >= 1)
    for row in rows:
        sums = {}
        for (i, a), c in row.items():
            for b in xs:
                t = tuple(x+z for x, z in zip(a, b))
                sums[t] = sums.get(t, 0) + c*y[i, b]
        s.add([u == 0 for u in sums.values()])
    return s.check() == z3.sat


def check_faces():
    tests = 0
    for n in (2, 3):
        zero, exps = (0,) * n, [tuple(int(i == j) for i in range(n)) for j in range(n)]
        for a in (-3, -2, -1, 0, 1):
            p = {(0, zero): 1, (0, tuple(2*x for x in exps[0])): 1, (0, exps[0]): a}
            p.update({(0, u): 1 for u in exps[1:]})
            row = {**p, (1, zero): -1}
            trace = []
            yes = positive_kernel([row], 2, n, trace=trace)
            require(yes == (a >= -1) == bounded_solution([row], 2, n, 3), ("face", row))
            if a == -2:
                require(any(e[0] == "missing direction" for e in trace), "missed the lowest face")
            if a == -3:
                require(trace[-1][0] == "real obstruction", "missed the positive zero")
            tests += 1
        # Strictly positive pointwise but with a bad face after an injective
        # substitution of unbounded index. The apparent extra dimensions drop out.
        p, q = (17, -21) + (0,) * (n-2), (1, 3) + (0,) * (n-2)
        f = {(0, zero): 1, (0, p): -2, (0, tuple(2*x for x in p)): 1, (0, q): 1}
        require(not positive_module([f], 1, n), "tilted bad face")
        f[0, p] = -1
        require(positive_module([f], 1, n), "tilted good face")
        tests += 2

    # Each axis face has a positive leading coefficient. The bad weight
    # is tied on the diagonal X=Y, giving the square (X-Y)^2.
    f = {(0, (2, 0)): 1, (0, (1, 1)): -2, (0, (0, 2)): 1, (0, (0, 0)): 1}
    require(not positive_module([f], 1, 2), "missing a non-axial direction")
    print(f"Point, face and coordinate substitution tests: {tests+1}, including one diagonal-only failure.")


def check_shifts():
    rng = Random(2718)
    tests = 0
    # Two strict inequalities with a real shift solution and no integer one.
    narrow = [((0,), 1, 0, 1), ((1,), 0, 1, 1)]
    require(z3.is_false(_projection(narrow, (1,), 2)), "open unit gap")
    require(z3.is_true(_projection(narrow, (2,), 2)), "scaling integrality")
    for k in range(1, 5):
        for _ in range(45):
            conditions = []
            for _ in range(rng.randrange(1, 9)):
                a = tuple(rng.randrange(-3, 4) for _ in range(2))
                i, j = rng.randrange(k), rng.randrange(k)
                c = rng.randrange(2)
                conditions.append((a, i, j, c))
                if not c:
                    conditions.append((tuple(-x for x in a), j, i, 0))
            v = tuple(rng.randrange(-5, 6) for _ in range(2))
            shifts = [z3.Int(f"s{i}") for i in range(k)]
            solver = z3.SolverFor("QF_LIA")
            for a, i, j, c in conditions:
                solver.add(sum(x*y for x, y in zip(a, v)) + shifts[i] - shifts[j] >= c)
            projected = _projection(conditions, v, k)
            require(z3.is_true(projected) == (solver.check() == z3.sat), "shortest paths")
            tests += 1
    print(f"Integer shifts: {tests} comparisons with direct integer feasibility and an open unit gap.")


def check_modules():
    z, a, b = (0, 0), (1, 0), (0, 1)
    # Both input rows have leading part (1,0) at this weight. The second
    # coordinate appears in the initial module only after cancellation.
    basis = [{(0, a): 1, (1, z): -1}, {(0, a): 1, (1, z): 1}]
    _, leading = _cell(_homogenize(basis), (1, 1), (0, 0))
    require({i for f in leading for i, _ in f} == {0, 1}, "initial generators must be completed")
    require(positive_module(basis, 2, 2), "leading cancellation")
    # A nontrivial stable failure with both coordinates seeing all generators.
    gen = {(0, z): 1, (0, a): -2, (0, (2, 0)): 1, (0, b): 1}
    rows = [{**gen, (1, z): 1}, {**gen, (1, a): 1}]
    for c in (-2, -1):
        for row in rows:
            row[0, a] = c
        require(positive_module(rows, 2, 2) == (c == -1), "all first entries lie in the same ideal")
    # Check syzygies independently and compare a grid of decisions to
    # finite witness searches with a known witness or a point obstruction.
    count = 0
    for i, j in product(range(-1, 2), repeat=2):
        matrix = [{(0, (2, 0)): 1, (0, z): 1, (0, a): i,
                   (1, b): -1, (2, (1, 1)): -1},
                  {(1, z): 1, (2, b): j}]
        for f in _syzygies(matrix, 3, 2):
            for row in matrix:
                out = {}
                for (l, p), c in f.items():
                    for (m, q), d in row.items():
                        if l == m:
                            t = tuple(x + y for x, y in zip(p, q))
                            out[t] = out.get(t, 0) + c*d
                require(not any(out.values()), "computed syzygy")
        # j >= 0 rules out even positive evaluations. j = -1 works
        # after multiplying the first quadratic by (1+X).
        result = positive_kernel(matrix, 3, 2)
        require(result == (j == -1) == bounded_solution(matrix, 3, 2, 4), "matrix problem")
        count += 1
    print(f"Module tests: hidden initial generator, shared ideal, and {count} two-equation systems.")


def check_edges():
    require(positive_kernel([], 0, 0) and positive_kernel([], 3, 2), "empty system")
    require(not positive_module([], 3, 0) and positive_module([], 0, 0), "empty generating set")
    require(not positive_module([{(0, ()): 1}], 2, 0), "inactive coordinate")
    require(positive_kernel([{(0, ()): 1, (1, ()): -5}], 2, 0), "constant feasible")
    require(not positive_kernel([{(0, ()): 1, (1, ()): 5}], 2, 0), "constant infeasible")
    for f in [{(2, (0,)): 1}, {(0, ()): 1}, {(0, (0,)): 0.5}]:
        try:
            positive_module([f], 1, 1)
        except (ValueError, TypeError):
            continue
        raise AssertionError("invalid polynomial accepted")


if __name__ == "__main__":
    check_edges()
    check_univariate()
    check_shifts()
    check_faces()
    check_modules()
    print("All Laurent positivity checks passed.")
