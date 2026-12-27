"""Two copies of the same rotating output action, with a full eight-space."""
from itertools import product
from sympy import Matrix, eye, diag, kronecker_product as kron
from check_exchange import I, J, R, make_table, reverse
from check_four_site import dimension


def tensor(u, v):
    x, y, w, z = u[:2, :], u[2:, :], v[:2, :], v[2:, :]
    first = x*w.T + (y.T*(I+J)*z)[0]*J
    return first.reshape(4, 1).col_join(kron(x, z)+kron(w, y))


def check():
    basis = eye(4).columnspace()
    table = Matrix.hstack(*(tensor(x, y) for x, y in product(basis, repeat=2)))
    assert table.rank() == 8 and dimension(table) == 6
    for u in (basis[0], basis[2], basis[0]+basis[2], basis[1]+basis[3]):
        expected = 3 if u[:2, :] == Matrix.zeros(2, 1) else 4
        assert Matrix.hstack(*(tensor(u, v) for v in basis)).rank() == expected
        assert Matrix.hstack(*(tensor(v, u) for v in basis)).rank() == expected
    print('Ranks 4,4,8. Pure V slices have rank 3 on both sides. Lie dimension 6.')
    samples = make_table(73)
    assert any(t*t < 1 for _, _, t in samples[1:])
    eqs = 0
    for i, j in [(d % 5, d+d % 5) for d in range(1, 25)
                 if abs(samples[d][2]) > 1][:10]:
        A, D = samples[i][0], samples[j][0]
        g, k = reverse(A.inv()*D)
        k = k*R
        assert k.T*(I+J)*k == g.det()*(I+J)
        P = diag(g, k)
        change = diag(kron(g, g), kron(g, k))
        left, right = (diag(kron(m, I), kron(m, I)) for m in (A, D))
        out = right*change*left.inv()
        assert out == left*change*right.inv()
        assert out*left*table == right*table*kron(P, P)
        assert out*right*table == left*table*kron(P, P)
        eqs += 32
    assert eqs == 320
    print('10 rational reversals in both directions,', eqs, 'basis equations.')


if __name__ == '__main__':
    check()
