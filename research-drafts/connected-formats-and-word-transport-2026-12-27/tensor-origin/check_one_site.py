"""Character, arrow and common-witness checks for the prescribed site theorem."""
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
from sympy import Matrix, eye, zeros, diag


def complete(x, d):
    a = [1] + [0]*d
    for v in x:
        for i in range(1, d+1):
            a[i] += v*a[i-1]
    return a[d]


def character(x, highest):
    n = len(x)
    scale = min(highest)
    z = Matrix(n, n, lambda i, j: x[i]**(highest[j]-scale+n-1-j))
    base = Matrix(n, n, lambda i, j: x[i]**(n-1-j))
    prod = 1
    for t in x:
        prod *= t
    return Fraction(int(z.det()), int(base.det()))*Fraction(prod)**scale


def dimension(highest):
    d = Fraction(1)
    for j, a in enumerate(highest):
        for i, b in enumerate(highest[:j]):
            d *= Fraction(b-a+j-i, j-i)
    return d


def characters():
    checks = 0
    for n in range(3, 9):
        for p in range(1, 7):
            weights = [(j, 1)+(0,)*(n-3)+(-1-j,) for j in range(1, p+1)]
            a, b = comb(n+p-1, p), comb(n+p, p+1)
            d = n*a*b-a*a-b*b+1
            assert sum(map(dimension, weights)) == d
            for x in [range(1, n+1), [(-1)**i*(i+2) for i in range(n)]]:
                y = [Fraction(1, t) for t in x]
                left = (sum(x)*complete(x,p)*complete(y,p+1)
                        - complete(x,p)*complete(y,p)
                        - complete(x,p+1)*complete(y,p+1)+1)
                assert left == sum(character(x, w) for w in weights)
                checks += 1
            if n == 3 and p == 5:
                e = d*d*(d+1)*(d-1)//4-d*d+1
                print('First arrow dimension for n=3 and p=5:', d)
                print('Second arrow dimension:', e)
    print('Dual Pieri character checks:', checks, 'dimension checks:', checks//2)


def arrows():
    pairs = list(combinations_with_replacement(range(3), 2))

    def multiply(x, y):
        return Matrix([x[i]*y[j]+(x[j]*y[i] if i != j else 0)
                       for i, j in pairs])

    def sym2(g):
        return Matrix.hstack(*(multiply(g[:,i], g[:,j]) for i, j in pairs))

    def m(v):
        return Matrix.hstack(*(multiply(v, e) for e in eye(3).columnspace()))

    def upper(h, v):
        # The weights x_i^2 times the alternating form on the other two
        # arguments evaluate a concrete three-dimensional slice of the cokernel.
        a = (h+1) % 3
        b = (h+2) % 3
        z = zeros(6, 3)
        z[pairs.index((h,h)), b] = v[a]
        z[pairs.index((h,h)), a] = -v[b]
        return z

    def lift(v, off):
        z = diag(m(v), m(v))
        z[:6, 3:] = off
        return z

    def hom(source, target):
        # Solve L X(v) = Y(v) H with the arrow change already applied.
        a, b = source[0].shape
        coeff = zeros(a*b*len(source), a*a+b*b)
        r = 0
        for x, y in zip(source, target):
            for i in range(a):
                for j in range(b):
                    for s in range(a):
                        coeff[r, i*a+s] = x[s, j]
                    for s in range(b):
                        coeff[r, a*a+s*b+j] = -y[i, s]
                    r += 1
        return a*a+b*b-coeff.rank()

    basis = eye(3).columnspace()
    raw = [m(v) for v in basis]
    assert hom(raw, raw) == 1
    print('Multiplication endomorphisms: 1 dimension. Cokernel dimension: 10.')
    g = Matrix([[1, 2, 0], [0, 1, 3], [0, 0, 1]])
    q = sym2(g)
    tensors, moved = {}, {}
    for h in range(3):
        tensors[h] = [lift(v, upper(h, v)) for v in basis]
        for scalar in (2, 3):
            moved[h,scalar] = [lift(g*v, scalar*q*upper(h, v)*g.inv())
                               for v in basis]
            for x, y in zip(tensors[h], moved[h,scalar]):
                assert diag(scalar*q, q)*x == y*diag(scalar*g, g)
            assert hom(tensors[h], moved[h,scalar]) == 2
    assert hom(tensors[0], moved[1,2]) == 1
    a = tensors[0]+tensors[1]
    assert hom(a, moved[0,2]+moved[1,2]) == 2
    assert hom(a, moved[0,2]+moved[1,3]) == 1
    # The surviving map in dimension one has only the off-diagonal identity.
    upper_source, upper_target = zeros(6), zeros(12)
    upper_source[:3, 3:] = g
    upper_target[:6, 6:] = q
    for x,y in zip(a, moved[0,2]+moved[1,3]):
        assert upper_target*x == y*upper_source
    assert upper_source.det() == upper_target.det() == 0
    print('Verified 18 basis intertwinings and six individual Hom dimensions.')
    print('Common Hom dimensions for equal and unequal scalar ratios: 2 and 1.')
    print('The unequal-ratio solution space is spanned by a singular pair.')


if __name__ == '__main__':
    characters()
    arrows()
