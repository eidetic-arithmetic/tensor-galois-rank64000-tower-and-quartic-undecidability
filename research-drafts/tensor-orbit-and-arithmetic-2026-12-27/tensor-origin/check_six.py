"""Exact descent, unit, and stabilizer tests for the six-dimensional construction."""
from itertools import product

from sympy import Matrix, sqrt, expand, eye
from check_tower import lie_dimension

signs = (1, -1)
pairs = list(product(signs, repeat=2))
triples = list(product(signs, repeat=3))


def edges(t, r, s):
    """Nonzero entries of the split trilinear array, r²=5 and s²=29."""
    def low(i):
        return signs.index(i)

    def high(i, j):
        return 2+pairs.index((i, j))

    array = {}
    for i, j in pairs:
        array[high(i, j), low(i), low(j)] = 1
        array[low(i), high(i, j), low(j)] = 1
        array[low(i), low(j), high(i, j)] = t
    for i, j, k in triples:
        array[high(j, k), high(i, -k), high(-i, -j)] = 1+i*r+j*s+k*r*s
    assert len(array) == 20
    assert all(len({edge[:a]+edge[a+1:] for edge in array}) == 20 for a in range(3))
    return array


def embedding(site, r, s):
    """Evaluation rows in the low quadratic basis and the basis 1,r,s,rs."""
    z = [r, s, r*s][site]
    rows = [[1, i*z, 0, 0, 0, 0] for i in signs]
    for a, b in pairs:
        i, j = [(a*b, a), (a, a*b), (a, b)][site]
        rows.append([0, 0, 1, i*r, j*s, i*j*r*s])
    return Matrix(rows)


def descended(t):
    r, s = sqrt(5), sqrt(29)
    f, g, h = [embedding(i, r, s) for i in range(3)]
    slices = [Matrix.zeros(6) for _ in range(6)]
    for (i, j, k), value in edges(t, r, s).items():
        pair = f[i, :].T * g[j, :]
        for pos in range(6):
            slices[pos] += pair * (value*h[k, pos])
    result = [m.applyfunc(expand) for m in slices]
    assert all(x.is_Integer for m in result for x in m)
    return result

def unital(slices):
    a = Matrix([0, 0, 1, 1, 0, 0])
    b = Matrix([0, 0, 1, 0, 1, 0])
    f = Matrix.vstack(*(a.T * m for m in slices))
    g = Matrix.vstack(*(b.T * m.T for m in slices))
    unit = f*b
    assert unit == g*a and f.det() and g.det()
    h, k = g.inv(), f.inv()
    out = [h.T * m * k for m in slices]
    assert Matrix.vstack(*(unit.T * m for m in out)) == eye(6)
    assert Matrix.vstack(*(unit.T * m.T for m in out)) == eye(6)
    return f, g, unit, out


def check():
    p, r, s = 109, 21, 47
    assert (r*r-5) % p == (s*s-29) % p == 0
    base = unital(descended(1))
    linear = unital(descended(2))
    for t in (1, 2, 3, -1):
        array = edges(t, r, s)
        a = [0, 0]+[1+j*k*r for j, k in pairs]
        b = [0, 0]+[1+i*k*s for i, k in pairs]
        x, y = Matrix.zeros(6), Matrix.zeros(6)
        for (i, j, k), v in array.items():
            x[j, k] += v*a[i]
            y[i, k] += v*b[j]
        assert (x.det() % p, y.det() % p) == (58, 91)

        def operation(u, v, _a, _scale):
            return [array.get((u.index(1), v.index(1), k), 0) for k in range(6)]

        assert lie_dimension(6, p, operation) == 5
        data = unital(descended(t))
        assert data[:3] == base[:3]
        assert data[3] == [(2-t)*a+(t-1)*b for a, b in zip(base[3], linear[3])]
        print(f"t={t}. Lie dimension 5 mod 109, split determinants 58 and 91.")
    print("Rational determinants", base[0].det(), base[1].det())
    print("The two-sided unit is", list(base[2]))
    print("Integral descent and the affine pencil checked in all four cases.")


if __name__ == "__main__":
    check()
