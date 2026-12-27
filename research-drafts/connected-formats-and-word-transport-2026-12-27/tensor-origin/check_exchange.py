"""Exact checks of compact swap in sorted format (4,4,5).
Uses rational basis products and explicit reversors, not group classifiers.
"""
from itertools import product
from math import isqrt
from sympy import Matrix, Rational as Q, eye, diag, kronecker_product as kron
from sympy.solvers.diophantine.diophantine import sum_of_three_squares


def rot(c, s, n):
    return Matrix([[c, -s], [s, c]]) / n


X = rot(-4095, 128, 4097)
Y = rot(-255, 32, 257)
J = Matrix([[0, 1], [-1, 0]])
R = diag(1, -1)
a, b = Q(5, 4), Q(3, 4)
I = eye(2)


def valuation(t, p):
    assert t
    num, den = map(int, t.as_numer_denom())
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v, num*den % (8 if p == 2 else p)


def make_table(n):
    U = V = I
    out = []
    counts = [0, 0]
    for i in range(n):
        A = a*U + b*V*R
        assert A.det() == 1
        t = a*a*U[0,0]-b*b*V[0,0]
        if i:
            assert valuation(t, 257)[0] == -i
            delta = t*t-1
            e, r = valuation(delta, 2)
            assert e == 6+2*valuation(Q(i), 2)[0] and r == 1
            assert valuation((t+1)/(1+V[0,0]), 2) == (0, 1)
            counts[int(bool(delta > 0))] += 1
        out.append((A, U, t))
        U, V = U*X, V*Y
    print('2-adic square class and 257-adic trace valuation checked for', n-1,
          'positive gaps. Counts [failure, success]', counts)
    return out


def reverse(M):
    t = M.trace()/2
    delta = t*t-1
    assert delta > 0
    num, den = map(int, delta.as_numer_denom())
    # Delta has a square denominator, since t is a reduced fraction.
    v = isqrt(den)
    assert v*v == den
    u, p, q = sorted(sum_of_three_squares(num))
    assert delta*v*v == u*u+p*p+q*q and p*p+q*q
    C = M-t*I
    e = I[:, 0] if C[1,0] else I[:, 1]
    basis = Matrix.hstack(e, C*e)
    g = basis*Matrix([[u, -delta*v], [v, -u]])*basis.inv()
    k = Matrix([[p, q], [q, -p]])
    assert k.T*k == g.det()*I
    assert g*M*g.inv() == M.inv()
    return g, k


def tensor(x, y, twist):
    x1, x2, y1, y2 = x[:2,:], x[2:,:], y[:2,:], y[2:,:]
    return Matrix.vstack(x1.T*J*y1+x2.T*(I+twist*J)*y2,
                         kron(x1,y2)+kron(y1,x2))


def test_basis(table):
    eqs = 0
    for i,j in [(0,1), (1,3), (2,5), (1,5), (0,6), (8,11)]:
        A, U, _ = table[i]
        B, V, _ = table[j]
        assert (A*B.inv()).trace()/2 == table[j-i][2]
        g, k = reverse(A*B.inv())
        D = diag(g,k)
        R0 = diag(g.det(), kron(g,k))
        L, H = diag(A,U), diag(B,V)
        P = H.inv()*D*L
        assert P == L.inv()*D*H
        for x, y in product(eye(4).columnspace(), repeat=2):
            assert tensor(H*P*x,D*y,0) == R0*tensor(L*x,y,0)
            assert tensor(L*P*x,D*y,0) == R0*tensor(H*x,y,0)
            eqs += 2
        # The connected version uses a constant readout on the scalar
        # slice, and a nonzero skew part in B. Rotation on F disappears.
        g, k = reverse(A.inv()*B)
        k = k*R
        D = diag(g,k)
        R0 = diag(g.det(), kron(g,k))
        L, H = diag(1, kron(A,I)), diag(1,kron(B,I))
        R1 = H*R0*L.inv()
        assert R1 == L*R0*H.inv()
        for x,y in product(eye(4).columnspace(), repeat=2):
            assert H*tensor(D*x,D*y,1) == R1*L*tensor(x,y,1)
            assert L*tensor(D*x,D*y,1) == R1*H*tensor(x,y,1)
            eqs += 2
        # Direct sum with an additional scalar product gives format 556.
        S, T = diag(U, kron(A,I)), diag(V,kron(B,I))
        R2 = T*diag(g.det(), -g.det(), kron(g,k))*S.inv()
        assert R2 == S*diag(g.det(), -g.det(), kron(g,k))*T.inv()
        P5, Q5 = diag(D,1), diag(D,-g.det())
        for x,y in product(eye(5).columnspace(), repeat=2):
            old = extended(x,y)
            moved = extended(P5*x, Q5*y)
            assert T*moved == R2*S*old
            assert S*moved == R2*T*old
            eqs += 2
    print('Both 445 versions and the 556 extension checked on', eqs, 'basis-product equations.')


def extended(x,y):
    result = tensor(x[:4,:], y[:4,:], 1)
    return Matrix.vstack(result[:1,:], Matrix([x[4]*y[4]]), result[1:,:])


def check_ranks():
    for size, twist in [(4,0), (4,1), (5,1)]:
        op = extended if size == 5 else lambda x,y: tensor(x,y,twist)
        xs = eye(size).columnspace()
        table = [[op(x,y) for y in xs] for x in xs]
        out = size+1
        width = size*size
        parts = 2*width+out*out
        rows = Matrix.zeros(width*out, parts)
        for r,(i,j,k) in enumerate(product(range(size), range(size), range(out))):
            for u in range(size):
                rows[r,size*u+i] = table[u][j][k]
                rows[r,width+size*u+j] = table[i][u][k]
            for u in range(out):
                rows[r,2*width+out*k+u] = -table[i][j][u]
        dim = parts-rows.rank()
        assert dim == (6 if size == 4 else 8)
        print(f"Format ({size},{size},{out}), twist {twist}, stabilizer Lie dimension {dim}.")


if __name__=='__main__':
    test_basis(make_table(160))
    check_ranks()
