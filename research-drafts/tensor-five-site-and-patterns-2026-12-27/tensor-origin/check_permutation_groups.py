"""Exact checks for the two permutations over Q(sqrt(5),sqrt(41))."""

from itertools import permutations, product
from math import prod

from sympy import QQ, sqrt

K = QQ.algebraic_field(sqrt(5), sqrt(41))
e, f = (K.from_sympy(sqrt(d)) for d in (5, 41))
one = K.one
colors = range(4)
sigma = lambda i: i ^ 2
theta = lambda i: i ^ 1
E = [(-1)**(i & 1)*e for i in colors]
F = [(-1)**(i >> 1)*f for i in colors]


def field():
    assert 41 % 8 == 1 and 41 % 5 == 1 and 13**2 % 41 == 5
    squares = {t*t % 41 for t in range(41)}
    assert {7, -6 % 41}.isdisjoint(squares)
    w = [11+5*E[i]+(1+E[i])*F[i] for i in colors]
    a = [w[i]/w[theta(i)] for i in colors]
    for i in colors:
        assert w[i]*w[sigma(i)] == 28*E[i]
        assert a[i]*a[theta(i)] == one
        assert a[i]*a[sigma(i)] == -one
    assert len(set(a)) == 4
    print("The two residues of the unit at 41 are nonsquares.")
    print("The four conjugates of a are distinct, with relative norms 1 and -1.")
    return a


def tuples():
    for raw in product((-3, 1, 2), repeat=3):
        h = [K.convert(v) for v in raw]
        yield h + [-one/prod(h)]


def four():
    u = [(1+E[i])/K.convert(2) for i in colors]
    q = [1+E[i]+F[i] for i in colors]
    orbit = []
    tests = 0
    for _ in range(4):
        orbit.append(q)
        assert len({q[i]/q[sigma(i)] for i in colors}) == 4
        following = [q[theta(i)]/u[theta(i)] for i in colors]
        for h in tuples():
            d = [one, h[0]*h[2]/u[0]]*2
            z = [h[i]*d[i] for i in colors]
            for i in colors:
                assert z[i]/d[i] == h[i]
                assert q[i]*d[theta(i)]/z[sigma(i)] == h[i]*following[theta(i)]
                tests += 2
        q = following
    assert q == orbit[0] and orbit[2] == [-x for x in q]
    assert len(set(map(tuple,orbit))) == 4
    print(f"Four-cycle: {tests} arrow identities for 27 split multiplier choices.")

def swap(a):
    r = {(s,i): a[i] if s == (-1)**i else one
         for s in (1,-1) for i in colors}
    for s in (1,-1):
        assert prod(r[s,i] for i in colors) == -one
        for i in colors:
            assert r[-s,theta(i)]*r[s,i] == one
    allowed = {False: [], True: []}
    for pi in permutations(colors):
        t = (pi[1]-pi[0]) % 4
        if t not in (1,3) or any(pi[i] != (pi[0]+t*i) % 4 for i in colors):
            continue
        for reverse in allowed:
            if all(r[(-1 if t == 3 else 1)*s,pi[i]] ==
                   (one/r[s,i] if reverse else r[s,i]) for s,i in r):
                allowed[reverse].append(pi)
    assert allowed[False] == [tuple(colors)]
    assert allowed[True] == [tuple(map(theta, colors))]
    tests = 0
    for h in tuples():
        d = {}
        for s in (1,-1):
            d[s,0] = one
            for k in range(3):
                i = k*s % 4
                d[s,(i+s)%4] = d[s,i]*h[i]/r[s,i]
            for i in colors:
                ratio = d[s,(i+s)%4]/d[s,i]
                assert ratio == h[i]*r[-s,theta(i)]
                assert ratio*r[s,i] == h[i]
                tests += 2
    print(f"Swap: {tests} arrow identities, one allowed color permutation per direction.")


if __name__ == "__main__":
    a = field()
    four()
    swap(a)
