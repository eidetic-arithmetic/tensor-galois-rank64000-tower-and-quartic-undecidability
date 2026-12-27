"""Exact checks for the two separate steps of linear-swap.tex.

The slice test uses a small upper triangular algebra in place of
the general realization algebra. It checks the block identities only.
"""
from itertools import combinations
from sympy import Matrix, diag, eye, kronecker_product as kron, zeros

J = Matrix([[0, 1], [-1, 0]])
D0 = diag(1, -1)
pairing = kron(J, J)


def rotation(p):
    a, b = p
    return Matrix([[a, -b], [b, a]])


def frame(*cols):
    return Matrix.hstack(*cols)


def samples(count):
    xi = rotation(Matrix([3, 4]) / 5)
    eta = rotation(Matrix([5, 12]) / 13)
    p = q = Matrix([8, 15]) / 17
    for _ in range(count):
        w = kron(p, q)
        K = rotation(rotation(p) * q)
        assert K.T * K == eye(2)
        # Four coordinates representing the constant and the variable
        # entries of A. R uses a diagonal expression for each quadratic.
        weights = Matrix([[1, 1, 1, 1], [-63, 1, 1, 1],
                          [8, 8, 0, 0], [-8, 0, -8, 0]])
        R = pairing * diag(*w) * weights.T
        T = (w.T * pairing * R).T
        x, y = p[0]**2, q[0]**2
        assert T == Matrix([1, 1-64*x*y, 8*x, -8*y])
        yield p, q, w, K, R, T
        p, q = xi * p, eta * q


def exchange(X):
    """An involution interchanging the first two columns of a basis."""
    swap = diag(Matrix([[0, 1], [1, 0]]), eye(X.rows-2))
    return X * swap * X.inv()


def check_errors(a, b):
    p, q, w, _, R, T = a
    pp, qq, ww, _, RR, TT = b
    U, V = frame(p, pp), frame(q, qq)
    P, Q = exchange(U), exchange(V)
    L = kron(P, Q)
    # A linear exchange in the space of test coordinates. Membership
    # in the tensor site group is separate, checked by the trace test.
    g = exchange(frame(T, TT, *eye(4).columnspace()[:2]))
    assert L*w == ww and L*ww == w
    assert L.T * pairing * L == pairing
    assert g*T == TT and g*TT == T
    errs = (R-L*RR*g.T, RR-L*R*g.T)
    corrections = []
    for (u, v, z), err in zip(((p, q, w), (pp, qq, ww)), errs):
        assert z.T*pairing*err == zeros(1, 4)
        space = frame(kron(u, eye(2)), kron(eye(2), v))
        assert space.rank() == 3
        coeffs, free = space.gauss_jordan_solve(err)
        corrections.append(coeffs.subs({t: 0 for t in free}))
    # Interpolate one f on the q's and one k on the p's.
    def phi(u, v):
        coords, dual = U.inv()*u, V.inv()*v
        f = sum((dual[i]*c[:2, :] for i, c in enumerate(corrections)), zeros(2, 4))
        k = sum((coords[i]*c[2:, :] for i, c in enumerate(corrections)), zeros(2, 4))
        return kron(u, eye(2))*f + kron(eye(2), v)*k

    assert L*R*g.T + phi(pp, qq) == RR
    assert L*RR*g.T + phi(p, q) == R


def check_slices(rows):
    # Matrix units 11,12,22 of the upper triangular algebra.
    N, d = 3, 4
    unit = Matrix([1, 0, 1])
    mu = zeros(N, N*N)
    mu[0, 0] = mu[1, 1] = mu[1, 5] = mu[2, 8] = 1
    M = frame(*mu.nullspace())
    b = M.cols
    assert b == N*N-N and mu*kron(unit, eye(N)) == eye(N)
    psi = diag(1, -1, 1)
    Z = M.gauss_jordan_solve(kron(psi, psi)*M)[0]
    assert mu*kron(psi, psi) == psi*mu
    assert kron(psi, psi)*M == M*Z
    e1 = Matrix([1, 0])
    mark = Matrix([0, 1, 0])

    def sliced(K, sign):
        # Rows are ordered matrix entries in the first two sites.
        # Columns are third-site slices.
        core = kron(e1, unit, sign*mark).reshape(2*N, N)
        special = diag(core, K, K)
        rest = kron(eye(2), M)*kron(K.T, eye(b))
        cols = [special.reshape(special.rows*special.cols, 1)]
        for j in range(2*b):
            piece = diag(rest[:, j].reshape(2*N, N), zeros(d))
            cols.append(piece.reshape(piece.rows*piece.cols, 1))
        return frame(*cols)

    count = 0
    for a, b2 in combinations(rows, 2):
        K, H = a[3], b2[3]
        L = H*D0*K.inv()
        assert L == K*D0*H.inv()
        P, Q = diag(kron(D0, psi), L, L), diag(psi, D0, D0)
        third = diag(1, kron(L, Z.inv().T))
        first, second = sliced(K, 1), sliced(H, -1)
        assert first.rank() == second.rank() == 1+2*b
        assert kron(P, Q)*first*third.T == second
        assert kron(P, Q)*second*third.T == first
        count += 1
    return count

if __name__ == "__main__":
    rows = list(samples(7))
    for a, b in combinations(rows, 2):
        check_errors(a, b)
    print("Bidegree extraction, common linear swaps and two-error interpolation verified on 21 pairs.")
    print(f"Upper triangular test algebra. Both block identities verified on {check_slices(rows)} pairs.")
