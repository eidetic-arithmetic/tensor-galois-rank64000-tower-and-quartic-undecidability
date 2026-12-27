"""Exact equations for both connected four-register rectangles."""
from itertools import product
from sympy import Matrix, eye, diag, kronecker_product as kron
from check_exchange import I, J, R, X, Y, a, b, tensor, reverse, make_table


def model446(x, y):
    z = tensor(x, y, 1)
    return Matrix.vstack(z[:1, :], Matrix([0]), z[1:, :])


def model456(x, y):
    u, v, s = x[:2, :], x[2:, :], y[0]
    w = y[1:, :].reshape(2, 2)
    return Matrix.vstack(s*u, w*J*v, s*v+w.T*J*u)


def audit(model, width, rank, stabilizer):
    xs = eye(4).columnspace()
    ys = eye(width).columnspace()
    table = [[model(x, y) for y in ys] for x in xs]
    outputs = Matrix.hstack(*(r for row in table for r in row))
    assert outputs.rank() == rank
    assert Matrix.hstack(*(Matrix.vstack(*r) for r in table)).rank() == 4
    assert Matrix.hstack(*(Matrix.vstack(*r) for r in zip(*table))).rank() == width
    parts = 16+width**2+36
    linear = Matrix.zeros(4*width*6, parts)
    for n, (i, j, h) in enumerate(product(range(4), range(width), range(6))):
        for u in range(4):
            linear[n, 4*u+i] = table[u][j][h]
        for u in range(width):
            linear[n, 16+width*u+j] = table[i][u][h]
        for u in range(6):
            linear[n, 16+width**2+6*h+u] = -table[i][j][u]
    assert parts-linear.rank() == stabilizer
    print(model.__name__, 'support ranks', (4, width, rank),
          'stabilizer Lie dimension', stabilizer)
    return outputs


def test456(table, i, j):
    a0, a1 = table[2*i][0], table[2*j][0]
    k, g = reverse(a0.inv()*a1)
    assert g.det() == -k.det()
    first = diag(g, k)
    second = diag(1, kron(g, k)/g.det())
    action = diag(kron(R, g), k)
    left = diag(kron((X*Y)**i, (X*Y.inv())**i), a0)
    right = diag(kron((X*Y)**j, (X*Y.inv())**j), a1)
    output = right*action*left.inv()
    assert output == left*action*right.inv()
    for x, y in product(eye(4).columnspace(), eye(5).columnspace()):
        original = model456(x, y)
        moved = model456(first*x, second*y)
        assert output*left*original == right*moved
        assert output*right*original == left*moved
    return 40


def test446(table, i, j, base):
    A, U, _ = table[i]
    B, V, _ = table[j]
    g, improper = reverse(A.inv()*B)
    k = improper*R
    first = diag(g, k)
    left, right = diag(U, kron(A, I)), diag(V, kron(B, I))
    assert Matrix.hstack(left*base, right*base).rank() == 6
    frame = Matrix.hstack(U[:, 0], V[:, 0])
    flip = frame*Matrix([[0, 1], [1, 0]])*frame.inv()
    cross = kron(B, I)*kron(g, k)*kron(A.inv(), I)
    output = diag(g.det()*flip, cross)
    for x, y in product(eye(4).columnspace(), repeat=2):
        original = model446(x, y)
        moved = model446(first*x, first*y)
        assert output*left*original == right*moved
        assert output*right*original == left*moved
    return 32


def run():
    table = make_table(49)
    base = audit(model446, 4, 5, 12)
    audit(model456, 5, 6, 9)
    # Every entry must be a fixed rational linear form in the four registers.
    states, readings = [], []
    for n in range(25):
        U, V = X**(2*n), Y**(2*n)
        states.append(list(U[:, 0])+list(V[:, 0]))
        readings.append(list(kron((X*Y)**n, (X*Y.inv())**n))+list(a*U+b*V*R))
    assert Matrix(states).rank() == Matrix([s+t for s,t in zip(states, readings)]).rank() == 4
    print('456 output matrices lie in the four-register span at all 25 samples.')
    for mode in (446, 456):
        scale = 1 if mode == 446 else 2
        pairs = [(n % 4, n % 4+n) for n in range(1, 21)
                 if abs(table[scale*n][2]) > 1]
        total = sum(test446(table, i, j, base) if mode == 446
                    else test456(table, i, j) for i, j in pairs[:8])
        assert total == (256 if mode == 446 else 320)
        print(mode, 'both arrows on 8 positive pairs,', total, 'basis equations.')


if __name__ == '__main__':
    run()
