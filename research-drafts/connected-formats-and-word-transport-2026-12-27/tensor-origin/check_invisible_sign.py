"""Exact checks for Invisible-Sign.md, using SymPy."""
import sympy as sp

N = 8
basis = [sp.eye(N)[:, i] for i in range(N)]


def product(a, x, y):
    out = x[0] * y + y[0] * x
    out[0] -= x[0] * y[0]
    out[0] += x[1] * y[1] + x[2] * y[2] + 2 * x[3] * y[3]
    out[1] += x[2] * y[2] - 2 * x[3] * y[3]
    out[1] += a * sum(x[i] * y[i] for i in range(4, N))
    return out


def compare(sign):
    a, b, c, d = sp.symbols("a b c d")
    norm = a*a + b*b + c*c + d*d
    rotation = sp.Matrix([[a, -b, -c, -d], [b, a, -d, c],
                          [c, d, a, -b], [d, -c, b, a]])
    marker = (sp.eye(2) if sign == 1 else
              sp.Matrix([[0, sp.sqrt(2)], [1/sp.sqrt(2), 0]]))
    change = sp.diag(1, sign, marker, rotation)
    assert sp.expand(change.det() - norm**2) == 0
    for x in basis:
        for y in basis:
            error = (change * product(sign * norm, x, y)
                     - product(1, change * x, change * y))
            assert all(sp.expand(t) == 0 for t in error)


def dimensions():
    table = [[product(1, x, y) for y in basis] for x in basis]
    actions = [sp.zeros(N**3, N**2) for _ in range(3)]
    for i in range(N):
        for j in range(N):
            for u in range(N):
                for v in range(N):
                    col = N * u + v
                    pos = N * (N * i + j)
                    if i == v:
                        actions[0][pos:pos+N, col] = table[u][j]
                    if j == v:
                        actions[1][pos:pos+N, col] = table[i][u]
                    actions[2][pos + u, col] = table[i][j][v]
    left, right, out = actions
    zero = sp.zeros(*left.shape)
    lie = left.row_join(right).row_join(-out)
    centroid = left.row_join(zero).row_join(-out).col_join(
        zero.row_join(right).row_join(-out))

    def rank(matrix):
        return sp.polys.matrices.DomainMatrix.from_Matrix(matrix).rank()

    assert 3*N*N - rank(lie) == 8
    assert 3*N*N - rank(centroid) == 1


if __name__ == "__main__":
    compare(1)
    compare(-1)
    dimensions()
    print("Both symbolic signs, all 64 basis products per sign, Lie dimension 8, centroid dimension 1: OK")
