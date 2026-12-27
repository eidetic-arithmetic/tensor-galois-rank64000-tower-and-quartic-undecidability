"""Reproduce the integral comparisons and tangent checks of Tensor-Exact."""
from collections import Counter
from math import gcd
from random import Random
import json
from pathlib import Path

from exact_stabilizer import (table, cube, power, matrix_product, diag, lift,
                              equations, recover, scale)
from one_multiplication import linearized_dimension as tangents


def multiply(A, B):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def unimodular(n, rng):
    g = diag([1]*n)
    inv = diag([1]*n)
    for _ in range(3*n):
        i, j = rng.sample(range(n), 2)
        a = rng.choice([-2,-1,1,2])
        g[i] = [x+a*y for x,y in zip(g[i],g[j])]
        for row in inv:
            row[j] -= row[i]*a
    assert multiply(g, inv) == diag([1]*n)
    return g, inv


def transport(B, g, inv):
    n = len(g)
    entries = ((a,b,c,t*inv[i][a]*inv[j][b]*g[c][k])
               for i,j,k,t in B['entries']
               for a in range(n) for b in range(n) for c in range(n))
    return table(B['basis'], entries)


def equivariance():
    rng = Random(27454)
    count = 0
    for n in range(2, 6):
        for _ in range(12):
            B = table(list(range(n)), [[i,j,k,rng.randint(-2,2)]
                                       for i in range(n) for j in range(n)
                                       for k in range(n)])
            g, inv = unimodular(n, rng)
            B2 = transport(B, g, inv)
            assert equations(B, B2, (g,g,g))
            A, A2 = cube(B), cube(B2)
            for mod in [0,2,4,9,25]:
                P,Q,R = lift(g, inv, -1, -1, mod)
                assert equations(A, A2, (P,Q,R), mod)
                assert recover(P,Q,R,mod)[0] == scale(g,1,mod)
                P[0][1] += 1
                assert not equations(A, A2, (P,Q,R), mod)
                count += 1
    print("Dense products of ranks 2 through 5:", count,
          "comparisons lifted and recovered. All changed triples rejected.")


def conjugate(g, inv):
    return [[g[a][i]*inv[j][b] for i in range(2) for j in range(2)]
            for a in range(2) for b in range(2)]


def nonabelian():
    B = matrix_product(2)
    A = cube(B)
    first = [[1,1],[0,1]], [[1,-1],[0,1]]
    second = [[1,0],[1,1]], [[1,0],[-1,1]]
    g, h = conjugate(*first), conjugate(*second)
    G = lift(g, conjugate(*first[::-1]), 2, 3)
    H = lift(h, conjugate(*second[::-1]), 5, -7)
    assert all(equations(A,A,U) for U in (G,H))
    both = tuple(multiply(a,b) for a,b in zip(G,H))
    assert multiply(g,h) != multiply(h,g)
    assert equations(A,A,both)
    assert recover(*both) == (multiply(g,h),10,-21)
    dims = [(p,tangents(A,p),tangents(A,p,False)) for p in [2,3,5,7]]
    assert all((t,u)==(5,3) for p,t,u in dims)
    print("M2 input, 21-cube: composition of noncommuting witnesses verified.")
    print("Prime, independent tangent dimension, common tangent dimension:", dims)


def bitrank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def ranks(A):
    n = len(A["basis"])
    data = []
    for rev in (False, True):
        counts = [Counter(), Counter()]
        for v in range(1 << n):
            rows = [0]*n
            for i,j,k,c in A["entries"]:
                if rev:
                    i,j = j,i
                if (c & 1) and (v >> i) & 1:
                    rows[j] ^= 1 << k
            r = bitrank(rows)
            counts[v&1][r] += 1
            if v & 1:
                assert r >= n-1
            else:
                assert r <= (n-3)//2+2
        data.append([dict(sorted(c.items())) for c in counts])
    print("All 8192 binary input vectors on each side. Ranks by scalar 0,1:")
    print("Left:", data[0])
    print("Right:", data[1])


def integral():
    A, B = cube(power(2,-1)), cube(power(2,1))
    data = {"convention":"[i,j,k,c] adds c times basis k to basis i times basis j",
            "source":A,"target":B}
    assert data == json.loads(Path("exact-13.json").read_text())
    assert len(A['entries']) == len(B['entries']) == 43
    ranks(A)
    tally = Counter()
    for d in [2,3,4,5,6]:
        A, B = cube(power(d,-1)), cube(power(d,1))
        dims = [(p, tangents(A,p), tangents(A,p,False)) for p in [2,3,5,7,11]]
        for p, i, j in dims:
            assert j == int(d % p == 0) and i == j+2
        print("Exponent", d, "side", 4*d+5, "entries", len(A['entries']),
              "tangent dimensions", dims)
        for m in range(2, 65):
            roots = []
            for r in range(1,m):
                if gcd(m,r) > 1:
                    continue
                g = diag([pow(r,j,m) for j in range(d)])
                inv = diag([pow(r,-j,m) for j in range(d)])
                triple = lift(g,inv,r,-1,m)
                ok = equations(A,B,triple,m)
                assert ok == ((r**d+1) % m == 0)
                if ok:
                    roots.append(r)
                    assert recover(*triple,m)[0] == g
                tally[ok] += 1
            if d == 2 and m in [2,4,5,25]:
                print("  Modulo", m, "roots of -1:", roots)
                assert roots == {2:[1],4:[],5:[2,3],25:[7,18]}[m]
    print("Unit tests on all moduli 2..64:", sum(tally.values()), "of which",
          tally[True], "satisfy the full tensor equations.")


if __name__ == "__main__":
    nonabelian()
    equivariance()
    integral()
