"""Small exact audits for five-weights.tex and exchange-555.tex.

Check the cocharacter dimensions on the three support shapes, and
both arrows of the lifts in the case with no all-singleton entry.
The classification and the density argument are in the text.
"""
from itertools import product
from sympy import I, Matrix, Rational, diag, eye, zeros, cancel


def matchings(labels):
    return [{tuple(v[(j-i) % 3] for j in range(3))
             for t in labels for v in [(0, t, -t)]} for i in range(3)]


def ranks(edges):
    labels = [sorted(set(column)) for column in zip(*edges)]
    columns = [(i, t) for i, site in enumerate(labels) for t in site]
    matrix = Matrix([[int(e[i] == t) for i, t in columns] for e in edges])
    kernel = Matrix.hstack(*matrix.nullspace())
    sites = [kernel[[k for k, (j, _) in enumerate(columns) if j == i], :]
             for i in range(3)]
    assert all(len(set(map(tuple, site.tolist()))) == site.rows for site in sites)
    return kernel.cols, tuple(site.rank() for site in sites), not any(sum(kernel[:, j]) for j in range(kernel.cols))


def supports():
    zero = {(0, 0, 0)}
    labels = (1, -1, 2, -2)
    full = set.union(*matchings(labels))
    assert ranks(full | zero) == (4, (3, 3, 3), True)
    assert ranks(full) == (5, (4, 4, 4), False)
    repeated = set.union(*matchings((1, -1)))
    assert ranks(repeated | zero)[:2] == (3, (2, 2, 2))
    assert ranks(repeated)[:2] == (4, (3, 3, 3))
    extended = zero | {(t, -t, 0) for t in labels}
    for k, (a, b) in enumerate(product((1, -1), (2, -2)), 1):
        extended.update({(a, b, k), (b, a, k)})
    assert ranks(extended) == (5, (4, 4, 3), True)
    print('Three support shapes, including the repeated-weight alternative, verified.')


def composed(x):
    return (x[2] * x[0].inv().T * x[1]).applyfunc(cancel)


def pull(x, p, c=(1, 1, 1)):
    return [(c[i]*p[(i+1) % 3].T * x[i] * p[(i+2) % 3]).applyfunc(cancel)
            for i in range(3)]


def triplet(a, b, c):
    x = [Matrix([[1, a], [0, 1]]), Matrix([[b, 1], [0, 1]])]
    skew = Matrix([[0, c], [-c, 0]])
    x.append(skew * x[1].inv() * x[0].T)
    assert composed(x) == skew
    return x


def lift(x, y):
    # Pull x to y, with no quotient multipliers.
    p = diag(composed(y)[0, 1] / composed(x)[0, 1], 1)
    q = x[2].inv() * p.inv().T * y[2]
    r = (y[1] * p.inv() * x[1].inv()).T
    assert pull(x, (p, q, r)) == y
    return p, q, r


def turn():
    count = 0
    for a, b, c in product((-2, 1, 3), (-3, 2), (-1, 2, 5)):
        u, v = triplet(a, b, c), triplet(b, c, a)
        ratios = (Rational(a, b), Rational(c, a), Rational(2, c))
        uy = [m * r for m, r in zip(u, ratios)]
        vy = [m / r for m, r in zip(v, ratios)]
        x = [diag(s, t) for s, t in zip(u, v)]
        y = [diag(s, t) for s, t in zip(uy, vy)]
        changes = []
        for p, q in zip(lift(v, uy), lift(u, vy)):
            changes.append(Matrix.vstack(Matrix.hstack(zeros(2), q),
                                         Matrix.hstack(p, zeros(2))))
        assert pull(x, changes) == y and pull(y, changes) == x
        count += 1
    print('Real plane exchanges with the two pullbacks checked:', count)


def pair(z):
    z = cancel(z)
    return Matrix([[0, z], [z.conjugate(), 0]])


def reverse():
    shifts = [I, (3+4*I)/5, (5-12*I)/13, (-7+24*I)/25]
    cases = []
    c = (-1, 1, 1)
    for a, b in product(shifts, repeat=2):
        entries = (1+2*I, 3-I, I/(5+5*I))
        assert cancel(entries[0]*entries[1]*entries[2]) == I
        ratios = (a, b, (a*b).conjugate().expand())
        x = [pair(t) for t in entries]
        y = [pair((r*t).expand()) for r, t in zip(ratios, entries)]
        assert composed(y) == composed(x) == -composed(x).T
        d = [cancel(g[0, 1]/(s*f[1, 0])) for f, g, s in zip(x, y, c)]
        assert cancel(d[0]*d[1]*d[2]) == 1
        # Column + maps to the - row by z, column - by its conjugate.
        p = [pair(z.conjugate()) for z in (1, d[2].conjugate(), d[1])]
        assert all((m*m).applyfunc(cancel) == eye(2) for m in p)
        cases.append((x, y, p))
    for first, second in zip(cases, cases[1:]+cases[:1]):
        x, y, p = [[diag(m, n) for m, n in zip(u, v)]
                   for u, v in zip(first, second)]
        assert pull(x, p, c) == y and pull(y, p, c) == x
    print('Reversals in conjugate bases with both pullbacks checked:', len(cases))


if __name__ == '__main__':
    supports()
    turn()
    reverse()
