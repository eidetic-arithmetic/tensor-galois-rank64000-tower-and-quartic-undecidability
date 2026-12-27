"""Symbolic and rational checks for permutation-norm.tex."""

from fractions import Fraction as Q
from itertools import product

from sympy import Matrix, symbols
from check_tower import basis, mul


def symbolic():
    r, s, z, w, u, v = symbols("r s z w u v")
    mat = Matrix([[0,u*r,z,0], [v*r,0,0,w], [z,0,0,v*s], [0,w,u*s,0]])
    expected = (u**2*r*s-z*w)*(v**2*r*s-z*w)
    assert (mat.det()-expected).expand() == 0
    x, y, p, q = symbols("x y p q")
    m = Matrix([[1,y], [-x,1-x*y]])
    d = Matrix([[0,p],[q,0]])
    assert d*m-m.adjugate()*d == Matrix.diag(q*y-p*x,q*y-p*x)
    print("The two slice quadrics and the antidiagonal reversal identity agree.")


def alt(a, b):
    t, x, y = a
    w, u, v = b
    return t*w+x*v-y*u, t*u+x*w, t*v+y*w


def act(M, v):
    r, a, b = v
    return (r, M[0]*a+M[1]*b, M[2]*a+M[3]*b)


def cayley():
    count = 0
    for a, b in product(range(-8,9), range(1,6)):
        d = Q(1+a*a, b*b)
        c = Q(1, 13)
        den = c*c-d
        M = tuple(u/den for u in (c*c+d, 2*c*d, 2*c, c*c+d))
        h = (a, -d*b, b, -a)
        for x, y in product(basis(3), repeat=2):
            z = alt(x, y)
            zz = alt(act(h,x), act(h,y))
            assert zz == act(h,z)
            assert act(M,act(h,act(M,z))) == zz
            count += 1
    print(f"Three-cube Cayley swaps: {count} ordered basis pairs.")


def bar(a):
    return a[0], -a[1]


def times(a, b):
    return mul(a, b, 5)


def zed(x, y):
    a, b = x[:2], x[2:]
    c, d = y[:2], y[2:]
    cross = tuple(i+j for i,j in zip(times(a,d), times(c,b)))
    return (2*times((1,1),times(a,bar(c)))[0],
            2*times((1,-1),times(b,bar(d)))[0], *cross)


def shear(k, a, upper):
    r, s, u, v = a
    return (r+k*s, s, u, v) if upper else (r, s+k*r, u, v)


def shears():
    count = 0
    for a, b in product(range(-4,5), range(-3,4)):
        n = a*a-5*b*b
        if not n:
            continue
        h = (a,b)
        x = Q(7, 4)
        y = x*n
        def change(v):
            return (*times(h,bar(v[2:])), *bar(v[:2]))
        def rev(v):
            return (n*v[1], v[0], *times(h,bar(v[2:])))
        def out(v):
            return shear(y,rev(shear(-x,v,False)),True)
        for u, v in product(basis(4), repeat=2):
            z = zed(u,v)
            zz = zed(change(u),change(v))
            assert zz == rev(z)
            assert out(shear(x,z,False)) == shear(y,zz,True)
            assert out(shear(y,z,True)) == shear(x,zz,False)
            count += 1
    squares = {j*j % 13 for j in range(13)}
    assert -1 % 13 in squares and 5 not in squares
    print(f"Four-cube shear swaps: both arrows on {count} ordered basis pairs.")
    print("At 13, -1 is a square and 5 is not.")


if __name__ == "__main__":
    symbolic()
    cayley()
    shears()
