"""The 4n+5 construction in Tensor-Exact. Python 3.11+, standard library.

A structure constant [i,j,k,a] contributes a times basis k to i times j.
Matrices act on columns. For arithmetic modulo m use mod=m. Use mod=0
for ordinary rational arithmetic. Products have integral coefficients.
"""
from collections import defaultdict
from fractions import Fraction



def table(names, entries):
    n = len(names)
    terms = defaultdict(int)
    for i, j, k, a in entries:
        if min(i, j, k) < 0 or max(i, j, k) >= n or type(a) is not int:
            raise ValueError("invalid structure constant")
        terms[i, j, k] += a
    return {"basis": list(names),
            "entries": [[*key, a] for key, a in sorted(terms.items()) if a]}


def cube(B):
    """Construct the sparse table from any finite product B."""
    n = len(B["basis"])
    if n < 1:
        raise ValueError("input rank must be positive")
    V = ["b"+str(i) for i in range(n)]+["p"+str(i) for i in range(n)]+["w"]
    names = ["1"] + V + ["e"] + ["dual_"+v for v in V] + ["f"]
    r = len(V)
    w, e, f = r, r+1, 2*r+2
    D = lambda i: r+1+i   # i is a full index in 1..r
    out = [(0, i, i, 1) for i in range(f+1)]
    out.extend((i, 0, i, 1) for i in range(1, f+1))
    out.extend((D(i), i, 0, 1) for i in range(1, r+1))
    out.append((f, e, 0, 1))
    out.extend((1+i, 1+j, D(1+n+k), a) for i,j,k,a in B["entries"])
    out.extend((i, w, D(n+i), 1) for i in range(1, n+1))
    out.append((w, w, D(w), 1))
    for y in (e, f):
        out.extend((n+i, y, D(i), 1) for i in range(1, n+1))
        out.append((w, y, D(w), 1))
    return table(names, out)


def power(d, a):
    """Input product for the equation r^d=a/a'."""
    if d < 2:
        raise ValueError("d must be at least 2")
    return table(["h"]+["x"+str(j) for j in range(1, d)],
                 [(0,j,j,1) for j in range(d)]+
                 [(j,1,j+1,1) for j in range(1, d-1)]+[(d-1,1,0,a)])


def matrix_product(d):
    return table(["E%d%d" % (i,j) for i in range(d) for j in range(d)],
                 [(i*d+j,j*d+k,i*d+k,1) for i in range(d)
                  for j in range(d) for k in range(d)])


def scalar_inverse(x, mod):
    if mod > 1:
        return pow(x, -1, mod)
    if mod == 0 and x:
        return Fraction(1, x)
    raise ValueError("nonunit or invalid modulus")


def scale(A, c, mod=0):
    return [[(a*c) % mod if mod else a*c for a in row] for row in A]


def diag(values):
    return [[a if i == j else 0 for j in range(len(values))]
            for i, a in enumerate(values)]


def lift(g, inv, c=1, d=1, mod=0):
    """Given g and g^{-1}, return the triple P,Q,R of Theorem 1.1."""
    n = len(g)
    if n < 1 or len(inv) != n or any(len(row) != n for row in (*g, *inv)):
        raise ValueError("square matrices required")
    scalar_inverse(c, mod)
    scalar_inverse(d, mod)
    H = diag([1]*(4*n+5))
    for i in range(n):
        for j in range(n):
            v = sum(g[i][k]*inv[k][j] for k in range(n)) - int(i == j)
            if (v % mod if mod else v):
                raise ValueError("incorrect inverse")
            for start in (1, 3*n+3):
                H[start+i][start+j] = g[i][j]
            for start in (1+n, 2*n+3):
                H[start+i][start+j] = inv[j][i]
    return tuple(scale(H, alpha, mod) for alpha in (c,d,c*d))


def recover(P, Q, R, mod=0):
    """Recover g and c,d from a comparison already verified on the products."""
    N = len(P)
    if N < 9 or (N-5) % 4:
        raise ValueError("incompatible tensor shape")
    n = (N-5)//4
    c, d = P[0][0], Q[0][0]
    H = scale(P, scalar_inverse(c, mod), mod)
    G = [row[1:n+1] for row in H[1:n+1]]
    inv = list(map(list, zip(*(row[n+1:2*n+1] for row in H[n+1:2*n+1]))))
    if lift(G, inv, c, d, mod) != tuple(scale(A, 1, mod) for A in (P,Q,R)):
        raise ValueError("not in normalized comparison form")
    return G, c, d


def equations(A, B, triple, mod=0):
    """Check B(Px,Qy)=R A(x,y) on all basis pairs. Does not test invertibility."""
    P, Q, R = triple
    n = len(A["basis"])
    if len(B["basis"]) != n or any(len(M) != n or any(len(r) != n for r in M)
                                   for M in triple):
        return False
    diff = defaultdict(int)
    for i, j, k, a in A["entries"]:
        for v in range(n):
            diff[i, j, v] += a*R[v][k]
    for i, j, k, a in B["entries"]:
        for s, x in enumerate(P[i]):
            if x:
                for t, y in enumerate(Q[j]):
                    if y:
                        diff[s,t,k] -= a*x*y
    return not any(a % mod if mod else a for a in diff.values())
