"""Exact checks for arity.tex and the matrix graph calculations."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def ternary(n):
    c, s = 1, 0
    pts = []
    # Omit the positive 5^i denominator in both coordinates.
    for i in range(n):
        assert c % 2 and not s % 2
        pts.append((c, s, F(s, c)))
        c, s = 3*c-4*s, 4*c+3*s
    assert len({x for _, _, x in pts}) == n
    yes = sums = 0
    for i, j, k in product(range(n), repeat=3):
        a, b, x = pts[i]
        c, d, y = pts[j]
        e, f, z = pts[k]
        u, w = a*c*e, a*c*(e+f)-b*d*e
        assert u % 2 and w % 2
        assert (u*w > 0) == (x*y-1 < z)
        yes += int(u*w > 0)
        assert (x+y == z*(1-x*y)) == (i+j == k)
        sums += int(i+j == k)
    print(f"Trilinear signs on {n**3} triples. Positive {yes}. Tangent sums {sums}.")


def matrix_swap(p):
    def det(A):
        a, b, c, d = A
        return (a*d-b*c) % p

    def mul(A, B):
        a, b, c, d = A
        e, f, g, h = B
        return ((a*e+b*g) % p, (a*f+b*h) % p,
                (c*e+d*g) % p, (c*f+d*h) % p)

    # Normalize the first vertex to the identity. A swap exists iff
    # there is an invertible H satisfying A H A = H.
    mats = [A for A in product(range(p), repeat=4) if det(A)]
    edges = 0
    for A in mats:
        actual = any(mul(mul(A, H), A) == H for H in mats)
        predicted = det(A) == 1 or det(A) == p-1 and (A[0]+A[3]) % p == 0
        assert actual == predicted
        edges += int(actual)
    print(f"GL2 over F_{p}. All {len(mats)} normalized pairs checked. Swaps {edges}.")

def tangents():
    count = 0
    for i, j, k in product(range(-6, 7), repeat=3):
        a, b, c = F(i, 2), F(j, 2), F(k, 2)
        d = (4*a-2*c-b*b)/2
        square = d*d == c*c and b*(d+c) == 0
        assert square == (4*a == b*b or (b == 0 and a == c))
        n = 10**6
        s, t = n*n-c, 2*n
        assert s*s + c*t*t == (n*n+c)**2
        value = s*s+b*s*t+a*t*t
        assert (isqrt(value.numerator)**2 == value.numerator
                and isqrt(value.denominator)**2 == value.denominator) == square
        count += 1
    print(f"Tangent and equal-form alternatives checked on {count} coefficient triples.")


if __name__ == "__main__":
    ternary(29)
    for prime in (3, 5, 7):
        matrix_swap(prime)
    tangents()
