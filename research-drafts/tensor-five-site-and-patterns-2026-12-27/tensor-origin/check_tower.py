"""Exact arithmetic and slice tests for the two-register comparison in Tensor-Origin."""
from functools import lru_cache
from math import gcd
from itertools import product
from fractions import Fraction as Q

from sympy import factorint, kronecker_symbol, primerange


def symbol(a, p):
    return int(kronecker_symbol(a, p))


def val(x, p=2):
    assert x
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def obstruction(a, b):
    g = gcd(a, b)
    both = abs((a//g)*(b//g))
    odd = []
    for q, e in factorint(both).items():
        if q != 2 and e % 2 and symbol(5, q) == -1 and symbol(145, q) == 1:
            odd.append(q)
    return sorted(odd), (-1)**(len(odd)+val(both))


def mul(p, q, rad=-5):
    x, y = p
    a, b = q
    return x*a+rad*y*b, x*b+y*a


@lru_cache(None)
def power(z, n):
    if not n:
        return (1, 0)
    y = power(z, n//2)
    yy = mul(y, y)
    return mul(z, yy) if n % 2 else yy


def xy(n):
    return power((11, 12), n)


def bit(n, h=1):
    x, y = xy(n)
    return val(n) % 2 == 1 and x*(x-h*y) > 0


def local_checks():
    for n in range(1, 18):
        c, d = xy(n)
        odd, sign = obstruction(d, c)
        assert sign == (-1)**(val(n)+1) and len(odd) % 2 == 1
        print("time", n, "selected odd factors", odd, "character", sign)
    for n in range(1, 501):
        x, y = power((10, 3), n)
        c, d = xy(n)
        assert 2*x*y*c == (x*x-5*y*y)*d
        assert c*c+5*d*d == 29**(2*n)
        assert val(d)-val(c) == val(n)+2
        if n % 2:
            assert val(x) == 1 and y % 2 == 1
            k = (n-1)//2
            assert val(y, 5) == k and symbol(y//5**k, 5) == -1
    count = 0
    for q in primerange(3, 3000):
        if q in (5, 29) or symbol(5, q) != -1:
            continue
        g = q-symbol(-5, q)
        assert g % 4 == 2
        a, b = 1, 0
        e = pow(29, -1, q)
        order = None
        for k in range(1, g+1):
            a, b = (11*a-60*b)*e % q, (12*a+11*b)*e % q
            if (a, b) == (1, 0):
                order = k
                break
        assert order is not None and (order % 2 == 1) == (symbol(145, q) == 1)
        count += 1
    print(f"Rotation identities through 500. Checked {count} odd inert primes below 3000.")


def recovery_checks():
    # Exact, uniform finite disjunction for h=1. The successful shifts
    # are observations of a return to the small interval around zero.
    assert power((100, 9), 8)[0] < 0
    x, y = xy(158)
    for v in (-9, 9):
        u, w = mul((-x, -y), (100, v))
        assert 0 < u < w
    for n in range(1, 161):
        answers = {bit(4*k*n) ^ bool(val(k) % 2) for k in range(1, 17)
                   if not bit(4*k*n+158)}
        assert answers == {bool(val(n) % 2)}
    for a, b in product(range(1, 257), repeat=2):
        x = 2*a if val(a) % 2 == val(b) % 2 else a
        assert (val(a) < val(b)) == (val(x+b) % 2 == val(x) % 2)
    print("One shift, 16 dilates: parity for 160 times. All 65536 valuation comparisons.")


# Tensor basis 1, K=(1,r,s,rs), F=(1,r), V=(1,i) twice.
# Here r^2=145, s^2=5, with separate conjugations in each norm.
def kmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    u, v = mul((a, b), (e, f), 145)
    w, z = mul((c, d), (g, h), 145)
    l, m = mul((a, b), (g, h), 145)
    p, q = mul((c, d), (e, f), 145)
    return u+5*w, v+5*z, l+p, m+q


def sigma(x):
    a, b, c, d = x
    return a, b, -c, -d


def norm(x):
    a, b, c, d = kmul(x, sigma(x))
    assert not c and not d
    return a, b


def tensor(x, y, t, a):
    u, v = x[0], y[0]
    out = [u*v, *(u*j+v*i for i, j in zip(x[1:], y[1:]))]
    out[0] += 2*mul((1, 1), mul(x[5:7], (y[5], -y[6]), 145), 145)[0]
    b = kmul((1, 0, 1, 0), kmul(x[1:5], sigma(y[1:5])))
    for j in (0, 1):
        out[5+j] += 2*t*b[j]
    for j in range(7, len(x), 2):
        p, q = x[j:j+2]
        r, s = y[j:j+2]
        out[0] += a*((p-q)*r+(p+q)*s)
    return tuple(out)


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def check_witness(b, t, n):
    e = tuple(Q(i, t) for i in norm(b))
    assert e[0]**2-145*e[1]**2 == 1

    def H(x):
        return (x[0], *kmul(b, x[1:5]), *mul(e, x[5:7], 145),
                *(v for j in range(7, n, 2) for v in mul(x[j:j+2], (2, 3), -1)))
    for x, y in product(basis(n), repeat=2):
        assert H(tensor(x, y, t, 13)) == tensor(H(x), H(y), 1, 1)


def lie_dimension(n, p=1009, operation=tensor):
    # Solve R T(x,y) = T(Px,y) + T(x,Qy) modulo a good prime.
    # This gives an upper bound in characteristic zero.
    table = [[operation(x, y, 1, 1) for y in basis(n)] for x in basis(n)]
    pivots = {}
    for i, j, k in product(range(n), repeat=3):
        row = {}
        for l in range(n):
            for index, v in ((l*n+i, table[l][j][k]),
                             (n*n+l*n+j, table[i][l][k]),
                             (2*n*n+k*n+l, -table[i][j][l])):
                if v % p:
                    row[index] = v % p
        while row:
            z = min(row)
            f = row[z]
            if z not in pivots:
                inv = pow(f, -1, p)
                pivots[z] = {i: a*inv % p for i, a in row.items()}
                break
            for l, val_l in pivots[z].items():
                c = (row.get(l, 0)-f*val_l) % p
                if c:
                    row[l] = c
                else:
                    row.pop(l, None)
    return 3*n*n-len(pivots)


def tower_checks():
    for n in (7, 11):
        for b, t in [((1, 0, 0, 0), 1), ((4, 1, 0, 0), -129),
                     ((2, 0, 1, 0), -1), ((6, 1, 0, 0), 109)]:
            check_witness(b, t, n)
        for i, j in product(basis(n), repeat=2):
            c, d = Q(-3, 5), Q(1, 13)
            for h in (-2, 0, 1):
                scaled = [c*x for x in tensor(i, j, d/c, 1-h*d/c)]
                base = tensor(i, j, 0, 1)
                step = tensor(i, j, 1, 1-h)
                assert scaled == [(c-d)*x + d*y for x, y in zip(base, step)]
        dim = lie_dimension(n)
        assert dim == {7: 5, 11: 9}[n]
        print(f"Side {n}: four full comparisons, three homogeneous readings, Lie dimension {dim}.")


if __name__ == "__main__":
    local_checks()
    recovery_checks()
    tower_checks()
