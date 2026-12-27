"""Exact symbolic checks for detecting the alignment and the final normality test."""
from itertools import combinations
from sympy import Matrix, Poly, Rational, diag, eye, expand, symbols, zeros


def cubic():
    u = Matrix(symbols('u1:5'))
    g = symbols('g1:5')
    a, b, c, d = symbols('a b c d')
    s = symbols('s13 s14 s23 s24')
    pairs = [(0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
    base = eye(4)
    matrix = diag(Matrix([[a, b], [c, d]]), *s)
    bivector = matrix * Matrix([(g[j]-g[i])*u[i]*u[j] for i, j in pairs])
    # Covector v -> vol(v ^ u ^ S(u ^ G u)).
    computed = Matrix([sum(t*Matrix.hstack(base[:, k], u, base[:, i], base[:, j]).det()
                           for (i, j), t in zip(pairs, bivector)) for k in range(4)])
    eta = {(i, j): v*(g[j]-g[i]) for (i, j), v in zip(pairs, [a, d, *s])}
    r = []
    for k in range(4):
        i, j, l = [t for t in range(4) if t != k]
        r.append((-1)**k * (eta[i, j]+eta[j, l]-eta[i, l]))
    A, B = c*(g[1]-g[0]), b*(g[3]-g[2])
    assert (computed-form(u, A, B, r)).applyfunc(expand) == zeros(4, 1)
    assert expand(sum(r)) == 0
    print('All four cubic coordinates agree identically with the exterior product.')


def form(u, A, B, r):
    x, y, z, w = u
    return Matrix([A*x*y*y+r[0]*y*z*w, -A*x*x*y+r[1]*x*z*w,
                   B*z*w*w+r[2]*x*y*w, -B*z*z*w+r[3]*x*y*z])


def lie():
    u = Matrix(symbols('u1:5'))
    A, B, t, s = symbols('A B t s')
    r, h, k, l = symbols('r1:5')
    R = form(u, A, B, [r, h, k, l])

    def coefficients(L):
        deriv = L.T*R+R.jacobian(u)*L*u
        return {expand(v) for entry in deriv for v in Poly(entry, *u).coeffs() if v}

    L = zeros(4)
    L[0, 2], L[3, 1] = t, s
    assert coefficients(L) == {t*A+s*r, t*A+s*k, t*h-s*B, t*l-s*B,
                               -2*t*A+s*h+s*l, 2*s*B+t*k+t*r}
    M = zeros(4)
    M[0, 1] = 1
    assert coefficients(M) == {A, -A, r+h, k, l}
    print('Short and long infinitesimals. All 6 and 5 nonzero coefficients match.')


def normality():
    # Eigenbasis for the volumes, followed by the two isotropic cross pairs.
    J2 = Matrix([[0, 1], [1, 0]])
    J = diag(1, -1, J2, J2)
    T = Matrix(6, 6, symbols('x0:36'))

    def star(A):
        return J*A.T*J

    def comm(A, B):
        return A*B - B*A

    def linearized(A, B):
        return comm(A, star(B)) + comm(B, star(A))

    count = 0
    for a, b, c in combinations([2, 3, 5, 7, 11], 3):
        S = diag(a, Rational(1, a), b, Rational(1, b), c, Rational(1, c))
        W = linearized(S, T).col_join(linearized(S.inv(), S.inv()*T))
        eqs = Matrix(list(W)).jacobian(list(T))
        assert eqs.rank() == 30
        assert eqs[:, list(range(0, 36, 7))] == zeros(72, 6)
        count += 1
    print('Base changes and polarized normality.', count,
          'simple spectra leave exactly the six diagonal directions.')


def quarter():
    # In the order 13, 23, 24, 14, a quarter turn cycles the labels.
    # The opposite labels are two steps apart and have the same eigenvalue.
    J = Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, 1, 0, 0]])
    z = symbols('z', nonzero=True)
    S = diag(z, 1/z, z, 1/z)
    assert S.T*J == J*S
    U, V = eye(4)[:, [0, 2]], eye(4)[:, [1, 3]]
    assert S*U == z*U and S*V == V/z
    assert [a.T*J*b for a, b in ((U, V), (V, U))] == [zeros(2)]*2
    assert (U.T*J*U).det() == (V.T*J*V).det() == -1
    print('Quarter turn. Opposite cross eigenspaces have internal rank 2 and mutual rank 0.')


if __name__ == '__main__':
    cubic()
    lie()
    normality()
    quarter()
