"""Export the two minimal swaps in rational bases, then check exact round trips.

Run with Python 3 and SymPy. By default read and verify Swap-Arrays.csv next
to this script. With --write regenerate it first. Entries use zero-based indices,
omitted coefficients are zero. The five-site table is a bilinear map with output
index k. The seven-site table is a trilinear form. See Swap-Formats.tex.
"""
import csv
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path
from sympy import QQ, sqrt

K = QQ.algebraic_field(sqrt(5), sqrt(41))
one, zero = K.one, K.zero
e, f = (K.from_sympy(sqrt(d)) for d in (5, 41))
I = range(4)
E = [(-1)**(i // 2)*e for i in I]
F = [(-1)**(i % 2)*f for i in I]
q = [1+E[i]+F[i] for i in I]
file = Path(__file__).with_name("Swap-Arrays.csv")


def bases(*sizes):
    # Each row is the expansion of an old coordinate in new coordinates.
    direct, inverse = [], []
    for n in sizes:
        s = len(direct)
        for i in range(n):
            row = [one] if n == 1 else ([one, E[2*i]] if n == 2 else
                                        [one, E[i], F[i], E[i]*F[i]])
            direct.append({s+j: x for j, x in enumerate(row)})
            inverse.append({s+j: one/(row[j]*n) for j in range(n)})
    return direct, inverse


def transpose(matrix):
    out = [{} for _ in matrix]
    for i, row in enumerate(matrix):
        for j, v in row.items():
            out[j][i] = v
    return out


def transform(t, maps):
    out = defaultdict(lambda: zero)
    for pos, a in t.items():
        for (i, x), (j, y), (k, z) in product(*(m[b].items() for b, m in zip(pos, maps))):
            out[i, j, k] += a*x*y*z
    return {b: a for b, a in out.items() if a}


def cube(sign):
    t = {(6, 6, 6): sign*one}
    for a in (0, 1):
        for r in range(3):
            pos = (6, 4+a, 5-a)
            t[pos[r:]+pos[:r]] = one
            for i in (2*a, 2*a+1):
                pos = (5-a, i, i ^ 1)
                t[pos[r:]+pos[:r]] = q[i] if r == 0 else one
    assert len(t) == 19
    return t


def planes():
    c = [(-12+7*E[i]+(2-E[i])*F[i])/(2*one) for i in I]
    u = [(1+E[i])/(2*one) for i in I]
    alpha = [5-E[i] for i in I]
    G, ell = {}, {}
    for i in I:
        j = i ^ 2
        G[j, j] = (one/F[j]+F[j]*alpha[i])/(2*one)
        G[j ^ 1, j] = (one/F[j]-F[j]*alpha[i])/(2*one)
        ell[i, j], ell[i, j ^ 1] = q[i], one+F[i]
        assert c[i]*c[i ^ 1] == alpha[i] and alpha[i]*u[i]**2 == alpha[j]
    x = {(0, j, j): one for j in range(8)}
    y = x.copy()
    for i in I:
        x[1+i, 4+(i ^ 1), i] = one
        for j in (i ^ 2, i ^ 3):
            x[1+i, j, 4+i] = ell[i, j]
            y[1+(i ^ 1), j, 4+(i ^ 1)] = c[i]*sum(
                ell[i, l]*G[l, j] for l in (j, j ^ 1))/alpha[i]
        for j in (i, i ^ 1):
            y[1+(i ^ 1), 4+i, j] = G[j, i]/(u[i]*c[i ^ 1])
    # One geometric exchange with product -1. Check both directions.
    h = [one, one, one, -one]
    lam = [one, one, one/u[0], one/u[0]]
    D = {(i,j): v*lam[j ^ 2] for (i,j), v in G.items()}
    for i in I:
        D[4+(i ^ 1), 4+i] = h[i]*c[i]*lam[i]
    for t, w in ((x, y), (y, x)):
        lhs, rhs = defaultdict(lambda: zero), defaultdict(lambda: zero)
        for (a,b,k), v in t.items():
            for (i,j), d in D.items():
                if j == k:
                    lhs[a,b,i] += d*v
        for (a,b,k), v in w.items():
            for (i,j), d in D.items():
                if i == b:
                    m = 1+((a-1) ^ 1) if a else 0
                    rhs[m,j,k] += (h[m-1] if m else one)*d*v
        assert all(lhs[p] == rhs[p] for p in set(lhs) | set(rhs))
    return x, y


def rank(rows, p):
    pivots = {}
    for row in rows:
        w = {i: a % p for i, a in row.items() if a % p}
        while w:
            j = min(w)
            if j not in pivots:
                pivots[j] = {i: a*pow(w[j], -1, p) % p for i, a in w.items()}
                break
            t = w[j]
            for i, a in pivots[j].items():
                b = (w.get(i, 0)-t*a) % p
                if b:
                    w[i] = b
                else:
                    w.pop(i, None)
    return len(pivots)


def verify_ranks(t, shape, p=59):
    rows = defaultdict(dict)
    flat = [defaultdict(dict) for _ in range(3)]
    for b, c0 in t.items():
        (v,) = c0.to_list()
        c = int(v.numerator)*pow(int(v.denominator), -1, p) % p
        for j, n in enumerate(shape):
            flat[j][b[j]][b[:j]+b[j+1:]] = c
            for i in range(n):
                rows[b[:j]+(i,)+b[j+1:]][j,b[j],i] = c
    assert tuple(rank(r.values(), p) for r in flat) == shape
    codim = rank(rows.values(), p)
    assert sum(n*n for n in shape) - codim == 5
    return codim


def main():
    a, ai = bases(1, 4)
    b, bi = bases(4, 4)
    g, gi = bases(4, 2, 1)
    cases = [("588", (5,8,8), planes(), (a,b,bi), (ai,bi,b)),
             ("777", (7,7,7), (cube(1), cube(-1)), (g,g,g), (gi,gi,gi))]
    records = []
    for name, shape, pair, direct, inverse in cases:
        for number, split in enumerate(pair, 1):
            t = transform(split, direct)
            assert all(len(x.to_list()) == 1 for x in t.values())
            assert transform(t, tuple(map(transpose, inverse))) == split
            codim = verify_ranks(t, shape)
            print(name, number, "nonzero entries", len(t), "full supports; Lie rank", codim)
            for pos, x in sorted(t.items()):
                records.append([name, str(number), *map(str, pos), str(x.to_list()[0])])
    header = ["format", "tensor", "i", "j", "k", "coefficient"]
    if sys.argv[1:] == ["--write"]:
        with file.open("w", newline="") as stream:
            csv.writer(stream, lineterminator="\n").writerows([header, *records])
    with file.open(newline="") as stream:
        assert list(csv.reader(stream)) == [header, *records]
    print("All", len(records), "rational entries verified; all four basis changes inverted.")


if __name__ == "__main__":
    main()
