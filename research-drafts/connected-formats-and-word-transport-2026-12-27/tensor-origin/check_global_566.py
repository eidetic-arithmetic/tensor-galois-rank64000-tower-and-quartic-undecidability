"""Exact checks for the two-register global norm reading."""
from itertools import product
from sympy import (Matrix, diag, expand, eye, factorint, isprime, kronecker_symbol,
                   n_order, primerange, sqrt, sqrt_mod, symbols, zeros)


def split(p, a):
    return kronecker_symbol(a, p) == 1


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def pencil():
    # All four embeddings of K, with adjacent conjugates over E.
    names = list(product((1, -1), repeat=2))
    r, s = sqrt(5), sqrt(61)
    f = Matrix([[1, i*r, j*s, i*j*r*s] for i, j in names])
    g = diag(Matrix([[1, r], [1, -r]]), f)
    c, d = symbols("c d")
    L, M = 2*(24*c+29*d)/61, (29*c-120*d)/61
    bases = Matrix([[1, s], [1, -s]])
    blocks, norms = [], []
    for i in (1, -1):
        phi = (1+i*r)/2
        q = expand(4*c*c-phi**2*(c*c+5*d*d))
        z = Matrix([[c, 5*phi**2*d], [d, (4-phi**2)*c]])
        assert expand(z.det()-q) == 0
        blocks.append((bases*z*bases.inv()).applyfunc(expand))
        norms.append(q)
    x = 2*(c*c-5*d*d)
    w = c*c+5*d*d
    assert expand(norms[0]*norms[1]-(x*x+x*w-w*w)) == 0
    z, adj = diag(*blocks), diag(*(b.adjugate() for b in blocks))
    assert (adj*z-diag(*(q*eye(2) for q in norms))).applyfunc(expand) == zeros(4)
    z6 = diag(eye(2), z)
    leading = diag(L*eye(2), M*eye(4))
    slices = []
    for h, (i, j) in enumerate(names):
        a, b = zeros(6), zeros(6)
        a[2+h, h//2] = 1
        b[1-h//2, 2+(h ^ 1)] = 1+i*r+j*s
        block = z6*a + b*diag(eye(2), adj)
        # Clear both leading entries in the conjugated equation.
        right = L*a+M*norms[h//2]*b
        left = diag(M*eye(2), L*eye(4))
        assert (left*block*z6-z6*right).applyfunc(expand) == zeros(6)
        slices.append(block)
    arrays = [leading]+[sum((f[j, k]*b for j, b in enumerate(slices)), zeros(6))
                        for k in range(4)]
    inv = g.inv()
    rational = [(inv*a*g).applyfunc(expand) for a in arrays]
    for a in rational:
        assert all(u.coeff(c).is_Rational and u.coeff(d).is_Rational
                   and u == c*u.coeff(c)+d*u.coeff(d) for u in a)
    assert Matrix.hstack(*(a.reshape(36, 1).subs({c: 29, d: 24})
                           for a in rational)).rank() == 5
    print("All five slices descend linearly over Q. Both conjugate determinants and four normalizations verified.")


def values():
    x, y, den = 1, 0, 1
    for n in range(1, 401):
        x, y, den = 29*x-120*y, 24*x+29*y, 61*den
        assert x*x+5*y*y == den*den
        assert valuation(2*y, 2)-valuation(x, 2) == 4+valuation(n, 2)
        assert x % 61
        u = 2*(x*x-5*y*y)
        a = u*u+u*den**2-den**4
        assert a % 2 and a % 61
        if n == 1:
            extra = u*u-u*den**2-den**4
            assert extra == 601*29881
            assert all(isprime(p) and split(p, 61) and split(p, 5)
                       for p in [601, 29881])
            first = a
        if n == 2:
            assert a == first*extra
        if n <= 12:
            chi = 1
            for q, e in factorint(abs(2*x*y)).items():
                if q not in (5, 61) and split(q, 305) and not split(q, 5):
                    chi *= (-1)**e
            assert chi == (-1)**valuation(n, 2)
    print("Parity of valuations through 400 and full character through 12. Seed 601 * 29881 verified.")


def ranks():
    inspected, lifts, missing = 0, 0, {}
    for q in primerange(3, 10000):
        if q in [5, 61] or not split(q, 5) or split(q, 61):
            continue
        eps = 1 if q % 4 == 1 else -1
        v = q-eps
        assert v % 4 == 0 and v % 61
        # Use the split or quadratic algebra directly.
        def power(n, modulus):
            def times(a, b, c, d):
                return ((a*c-5*b*d) % modulus, (a*d+b*c) % modulus)
            t = pow(61, -1, modulus)
            a, b = 29*t, 24*t
            x, y = 1, 0
            while n:
                if n % 2:
                    x, y = times(x, y, a, b)
                a, b = times(a, b, a, b)
                n //= 2
            return x, y

        def test(n, modulus):
            x, _ = power(2*n, modulus)
            return (4*x*x+2*x-1) % modulus

        assert power(v//2, q) == (q-1, 0)
        inspected += 1
        for n in range(1, 26):
            assert n % 2 == 0 or test(n, q)
            assert (test(n, q) == 0) == (test(61*n, q) == 0)
            lifts += 1
        if q % 8 != 5 or (q-1) % 5 or (q-1) % 25 == 0:
            continue
        root = sqrt_mod(-5, q)
        t = (29+24*root)*pow(61, -1, q) % q
        order = int(n_order(t, q))
        if order % 5:
            continue
        assert order % 20 == 0
        r = order//20
        assert r % 2 and r % 5 and r % 61
        assert not test(2*r, q)
        e = 1
        while not test(2*r, q**(e+1)):
            e += 1
        u = 1 if e % 2 else q
        for h in [0, 1, 7]:
            m = r*(u+q*q*h)
            if m % 5:
                assert valuation(test(2*m, q**(e+2)), q) % 2
        missing[q] = (r, e)
    assert missing
    print("Inert ranks", inspected, "valuation divisibility comparisons", lifts)
    print("Missing classes", len(missing), "first q -> (r,e)", list(missing.items())[:5])


if __name__ == "__main__":
    pencil()
    values()
    ranks()
