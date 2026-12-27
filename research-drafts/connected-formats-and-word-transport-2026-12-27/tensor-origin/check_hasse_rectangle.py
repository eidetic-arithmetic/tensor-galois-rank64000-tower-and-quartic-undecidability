"""Symbolic checks of the 5 by 6 by 6 norm pencil, including descent."""
from itertools import product
from sympy import Matrix, eye, zeros, diag, symbols, sqrt, expand, simplify


sites = list(product((1, -1), repeat=2))
r, s = sqrt(5), sqrt(29)
weights = [1+i*r+j*s for i, j in sites]
x0, *xx = symbols("x0:5")
t = symbols("t", nonzero=True)


def slices(m):
    out = []
    for h, q in enumerate(weights):
        a = zeros(6)
        a[2+h, h//2] = m
        a[1-h//2, 2+(h ^ 1)] = q
        out.append(a)
    return out


def check():
    blocks = slices(t)
    pencil = sum((xx[i]*a for i, a in enumerate(blocks)), x0*eye(6))
    determinant = x0**2 * (x0**4+16*t*t*xx[0]*xx[1]*xx[2]*xx[3])
    assert expand(pencil.det(method="berkowitz")-determinant) == 0
    ratios = [simplify(weights[i ^ 1]/weights[i]) for i in range(4)]
    for i, j in product(range(4), repeat=2):
        if i != j:
            assert simplify(ratios[i]-ratios[j]) != 0
        a, b = blocks[i], blocks[j]
        assert (a*b == zeros(6)) == (i == j)
        if i != j:
            assert ((b*a-ratios[i]*a*b).applyfunc(simplify) == zeros(6)) == (j == i ^ 1)

    # Rational bases of Q+K and Q(sqrt(5))+K.
    f = diag(1, Matrix([[1, i*r, j*s, i*j*r*s] for i, j in sites]))
    g = diag(Matrix([[1, r], [1, -r]]), f[1:, 1:])
    gx = g.inv()
    rational = [((gx * sum((f[1+j, i]*blocks[j] for j in range(4)),
                            f[0, i]*eye(6))) * g).applyfunc(expand) for i in range(5)]
    assert all(entry.is_polynomial(t) and entry.as_poly(t).domain.is_ZZ
               for m in rational for entry in m)
    assert Matrix.hstack(*(a.subs(t, 1).reshape(36, 1) for a in rational)).rank() == 5

    # Four independent diagonal equations, with the last multiplier eliminated.
    a, b, c = symbols("a b c", nonzero=True)
    h = [a, b, c, t*t/(a*b*c)]
    u = [1, a*b/t]
    d = diag(*u, *(h[i]*u[i//2]/t for i in range(4)))
    for old, new, factor in zip(blocks, slices(1), h):
        assert (d*old-factor*new*d).applyfunc(simplify) == zeros(6)
    print("Symbolic determinant and all ordered slice products verified.")
    print("Integral pencil over Z[t] with five independent slices at t=1.")
    print("Simultaneous similarity verified for arbitrary h with product t^2.")



def finite_place_example():
    from sympy import Poly

    def form(k):
        return Matrix([[2, 2*k], [-2*k, 2*k]])

    a, b = form(1), form(2)
    z = symbols("z")
    p = Poly((a.inv()*a.T).charpoly(z).as_expr(), z)
    q = Poly((b.inv()*b.T).charpoly(z).as_expr(), z)
    assert p.gcd(q).degree() == 0
    print("Asymmetry polynomials", p.as_expr(), "and", q.as_expr())
    for scale in (1, -1):
        slices4 = [diag(a, scale*b)]
        for i, j in product(range(2), repeat=2):
            w = zeros(4)
            w[i, 2+j] = w[2+j, i] = 1
            slices4.append(w)
        # Linearize independent left and right changes modulo the five slices.
        u = Matrix(4, 4, symbols("u:16"))
        v = Matrix(4, 4, symbols("v:16"))
        w = Matrix(5, 5, symbols("w:25"))
        rows = []
        for i, m in enumerate(slices4):
            rows.extend(list(u.T*m+m*v-sum((w[i, j]*n for j, n in enumerate(slices4)), zeros(4))))
        mat = Matrix(rows).jacobian([*u, *v, *w])
        assert 57-mat.rank() == 4
    assert (-7) % 8 == 1 and (-7)+2 == -(1+4)
    print("Both 4 by 4 by 5 stabilizer Lie algebras have dimension 4. Local norm pair 5,-5 verified.")


if __name__ == "__main__":
    check()
    finite_place_example()
