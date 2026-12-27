"""Exact trace, stabilizer, and rational exchange tests for the two compact graphs."""
from itertools import product

from sympy import Matrix, Rational as Q, eye, diag, zeros
from sympy.solvers.diophantine.diophantine import sum_of_three_squares


def rotation(c, s, d):
    return Matrix([[c, -s], [s, c]]) / d


X, Y = rotation(3, 4, 5), rotation(5, 12, 13)
reflection = diag(1, -1)
plane = Matrix([[0, 1], [-1, 0]])
omega = diag(plane, plane)
a, b = Q(5, 4), Q(3, 4)


def test_trace(length):
    powers = [(X**n, Y**n) for n in range(length)]
    matrices = [a*U + b*V*reflection for U, V in powers]
    assert all(A.det() == 1 for A in matrices)
    counts = [0, 0, 0, 0]
    for n, m in product(range(length), repeat=2):
        U, V = powers[abs(n-m)]
        M = matrices[n].inv()*matrices[m]
        h = M.trace()/2
        assert h == a**2*U[0, 0]-b**2*V[0, 0]
        assert (abs(h) == 1) == (n == m)
        assert ((5**(n+m)*h).as_numer_denom()[1] % 13 == 0) == (n != m)
        counts[0 if n == m else 1 if h > 1 else 2 if h < -1 else 3] += 1
    print(f"Exact half-trace on {length**2} ordered pairs. Loops, upper, lower, nonedges: {counts}.")
    return powers, matrices

def reverse(M):
    J = M-M.trace()*eye(2)/2
    delta = J.det()*(-1)
    assert delta > 0 and J*J == delta*eye(2)
    r = delta.as_numer_denom()[1]
    D = int(r*r*delta)
    odd, v = D, 0
    while odd % 2 == 0:
        odd //= 2
        v += 1
    m = 1 if v % 2 else 2
    x, z, t = sorted(sum_of_three_squares(m*D))
    y, w = r, (m-1)*r
    assert t and x*x+z*z+t*t == delta*(y*y+w*w)
    H = Matrix([[x, -y*delta, -z, -w*delta],
                [y, -x, w, z],
                [z, -w*delta, x, y*delta],
                [w, -z, -y, -x]])/t
    e = eye(2)[:, 0] if J[1, 0] else eye(2)[:, 1]
    P = Matrix.hstack(e, J*e)
    B = diag(P, P)
    h = B*H*B.inv()
    assert h.T*omega*h == omega
    assert h*diag(M, M) == diag(M.inv(), M.inv())*h
    return h


def tensor(x, y):
    s, t = x[0], y[0]
    v, w = x[1:, :], y[-4:, :]
    return Matrix([s*t + (v.T*omega*w)[0]] +
                  ([s*y[1]] if len(y) == 6 else []) +
                  list(s*w+t*v))


def samples(n, size, powers, matrices):
    return diag(1 if size == 5 else powers[n][0], matrices[n], matrices[n])

def check_swaps(powers, matrices):
    count = 0
    for n in range(1, 12):
        M = matrices[0].inv()*matrices[n]
        if abs(M.trace()) <= 2:
            continue
        h = reverse(M)
        for size in (5, 6):
            A, B = (samples(k, size, powers, matrices) for k in (0, n))
            P = diag(1, h)
            L = diag(1 if size == 5 else reflection, h)
            R = B*L*A.inv()
            assert R == A*L*B.inv()
            for x, y in product(eye(5).columnspace(), eye(size).columnspace()):
                image = tensor(P*x, L*y)
                assert R*A*tensor(x, y) == B*image
                assert R*B*tensor(x, y) == A*image
                count += 2
    assert count
    print(f"Both directions checked on actual basis products, {count} tensor equations.")


def check_rank(size):
    xs, ys = eye(5).columnspace(), eye(size).columnspace()
    table = [[tensor(x, y) for y in ys] for x in xs]
    parts = 25+2*size*size
    rows = zeros(5*size*size, parts)
    for r, (i, j, k) in enumerate(product(range(5), range(size), range(size))):
        for l in range(5):
            rows[r, 5*l+i] = table[l][j][k]
        for l in range(size):
            rows[r, 25+size*l+j] = table[i][l][k]
            rows[r, 25+size*size+size*k+l] = -table[i][j][l]
    dim = parts-rows.rank()
    assert dim == 16+(size == 6)
    print(f"Stabilizer Lie dimension for (5,{size},{size}) is {dim}.")


if __name__ == "__main__":
    check_swaps(*test_trace(36))
    check_rank(5)
    check_rank(6)
