"""Exact tests for the unit-spectrum shared-map construction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from sympy import Matrix, symbols, hessian
from check_tower import mul, val, lie_dimension, basis


def spin(x, y, a, scale=1):
    s, u, v = x
    t, w, z = y
    b = 2*((u+5*v)*w-5*(u+v)*z)
    return tuple(scale*i for i in (s*t+a*b, s*w+t*u, s*z+t*v))


@lru_cache(None)
def power(x, d, n):
    if n == 0:
        return (1, 0)
    u = power(x, d, n//2)
    y = mul(u, u, d)
    return mul(y, x, d) if n % 2 else y


def phase(p, n):
    d, k = {2: (5, 20), 3: (15, 30)}[p]
    r = Q(1-d*k*k, 1+d*k*k), Q(2*k, 1+d*k*k)
    return power(r, -d, n)


def parameter(p, n):
    return (1 if p == 2 else 23)*phase(p, 2*n)[1]


def valuation(x, p):
    return val(x.numerator, p)-val(x.denominator, p)


def compare(b, a, aa):
    def change(x):
        return x[0], *mul(b, x[1:], 5)
    assert b[0]**2-5*b[1]**2 == a/aa
    for x, y in product(basis(3), repeat=2):
        assert change(spin(x, y, a)) == spin(change(x), change(y), aa)


def norm_checks():
    r, s, t, a = symbols("r s t a")
    b = Matrix([[2, -10], [10, -10]])
    v = Matrix([[s, t]])
    q = a*r*r*b.det()-(v*b.adjugate()*v.T)[0, 0]
    c = Matrix([r, s, t])
    m = Matrix([[Matrix(spin(x, y, a)).dot(c) for y in basis(3)] for x in basis(3)])
    assert (m.det()-a*r*q).expand() == 0
    assert hessian(q.subs(a, 1), (r, s, t)).det() != 0
    dim = lie_dimension(3, operation=spin)
    assert dim == 3
    print(f"Singular slices factor as a line and a nonsingular conic. Lie dimension {dim}.")
    seen = {Q(1)}
    for p in (2, 3):
        hits = 0
        for n in range(1, 101):
            aa = parameter(p, n)
            assert aa not in seen
            seen.add(aa)
            assert valuation(aa, 23) == -2*n+(p == 3)
            assert valuation(aa, p) == valuation(parameter(p, 1), p)+val(n, p)
            if val(n, p) % 2:
                continue
            z = p**(val(n, p)//2)
            h, b = n, (z, 0)
            while h % p == 0:
                h //= p
                factor = phase(p, h) if p == 2 else (1, 2*phase(p, 2*h)[1])
                b = mul(b, factor, 5)
            compare(b, aa, parameter(p, h))
            hits += 1
        print(f"p={p}. Valuation and separation through 100, {hits} complete positive comparisons.")

def rotation(v, h):
    a, b = Q(3, 5), Q(4 if h >= 0 else -4, 5)
    return *mul(v[:2], power((a, b), -1, abs(h)), -1), v[2]


def value(i, x, y):
    if i % 2 == 0:
        a = 1
    else:
        a = parameter(2 if i % 4 == 1 else 3, 1+i//4)
    return rotation(spin(x, y, a), i//2)


def H(v):
    return v[0], -v[1], -v[2]


def midpoint_checks():
    count = 0
    for m in range(20):
        centers = set()
        for i in range(m):
            x, z = 2*i, 4*m-2*i
            centers.add((x, z))
            for j in (2*m, 2*m+1):
                for f, g in ((j, j), (x, z)):
                    for u, v in product(basis(3), repeat=2):
                        w = value(f, u, v)
                        assert value(g, H(u), H(v)) == rotation(H(rotation(w, -m)), m)
                count += 1
        assert len(centers) == m
    print(f"Reflections at even and odd centers verified on all input basis pairs in {count} cases.")


def digit_checks():
    for p in (2, 3):
        def lower(x, y):
            if x == 0 or y == 0:
                return x > 0
            k, t = val(x, p) % 2, val(y, p) % 2
            if k == t:
                return lower(p*x, y)
            return val(x+y, p) % 2 == k
        for x, y in product(range(100), repeat=2):
            assert lower(x, y) == ((val(x, p) if x else 100) < (val(y, p) if y else 100))
        for x in range(50):
            for q in (1, p, p*p, p**3):
                assert [r for r in range(p*q) if lower(q, abs(x-r))] == [x % (p*q)]
    print("Both valuation orders on [0,99], first four digits on [0,49].")


if __name__ == '__main__':
    norm_checks()
    midpoint_checks()
    digit_checks()
