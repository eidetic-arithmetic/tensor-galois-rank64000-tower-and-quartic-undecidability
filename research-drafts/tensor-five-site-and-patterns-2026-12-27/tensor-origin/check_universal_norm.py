"""Finite group tests for the initial hit and the two-norm reduction."""
from itertools import product
from math import gcd
from fractions import Fraction


def primary():
    shallow = deep = torsion = 0
    for p in (2, 3, 5, 7):
        for A in range(1, 7):
            N = p**A
            # One generator representative for every divisibility.
            for a in range(A+1):
                x = p**a % N
                for H in range(1, 8):
                    step = gcd(p**H, N)
                    if A > H and a >= H:
                        continue
                    for delta in range(0, N, step):
                        y = delta if x == 0 else delta//p**a
                        assert y % p == 0 and (x*y-delta) % N == 0
                        if A <= H:
                            shallow += 1
                        else:
                            deep += 1
            for H in range(1, A):
                for w in range(A-H):
                    # A>H+w.  A primary root of order p^w in the cyclic group.
                    x, theta = p**H, p**(A-w)
                    u = theta//x
                    assert u % p == 0 and (x*u-theta) % N == 0
                    torsion += 1
    print(f"Primary parts: {shallow} small orders, {deep} finite divisibilities, "
          f"{torsion} deep torsion cases.")


def two_norms():
    tested = 0
    for y, z, h in product(range(-10, 11), repeat=3):
        if not h:
            continue
        # x-r=h, x+r=(5y^2-29z^2)/h. Work with exact fractions.
        s = Fraction(5*y*y-29*z*z, h)
        x, r = (s+h)/2, (s-h)/2
        t = x*x-5*y*y
        assert t == r*r-29*z*z
        if not t or not s:
            continue
        # w = s + y sqrt(5) + z sqrt(29).
        a, b = s*s+5*y*y-29*z*z, 2*s*y
        assert (a, b) == (2*s*x, 2*s*y)
        assert (a*a-5*b*b)/(2*s)**2 == t
        tested += 1
    print(f"Common quadratic norm to a quartic norm times a square: {tested} tests.")


if __name__ == "__main__":
    primary()
    two_norms()
