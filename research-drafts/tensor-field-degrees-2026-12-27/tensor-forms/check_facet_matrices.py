"""Independent checks for the facet matrix calculation."""

from itertools import product

from sympy import Matrix, Symbol, sqrt, diag, eye, factor, kronecker_product as kron, zeros

from facet_matrices import matrix_test, multiplicities


def quadratic():
    # Test the tetrahedron with one three-site quadratic digit.
    for h in [2, 3, -1, 5]:
        q = Matrix([[0, 1], [h, 0]])
        u = [Matrix([[1, 1], [0, 0]]), Matrix([[0, 0], [1, -1]])]
        g = kron(eye(2), u[0]) + kron(q, u[1])
        p = Matrix([2, 0, 0, 2*h, 0, 2*h, 2*h, 0])
        x = eye(8)[:, 0] + eye(8)[:, 7]
        r = matrix_test([2]*3, p, [-h, 0, 1], [u]*3, [g]*3)
        assert r.dimensions == (4,) and r.algebra == (eye(4),)
        swap = Matrix([[0, 1], [1, 0]])
        assert kron(*[swap]*3)*r.source == r.source
        coords = r.source.gauss_jordan_solve(x)[0]
        assert r.target * coords == p
        assert not r.verify([eye(2)]*3)
        assert r.equations().rank() == 31
        # Direct products, constructed independently in site order.
        lhs, rhs = zeros(64, 1), zeros(64, 1)
        for m in product(range(2), repeat=3):
            for v in product(range(2), repeat=3):
                a = 4*m[0] + 2*m[1] + m[2]
                b = 4*v[0] + 2*v[1] + v[2]
                c = sum((2*m[i]+v[i])*4**(2-i) for i in range(3))
                lhs[c], rhs[c] = p[a]*x[b], p[a]*p[b]
        assert kron(g, g, g)*lhs == rhs
        # A product equivalence would preserve rational projective zeros.
        a, b = Symbol("a"), Symbol("b")

        def pencil(z):
            return factor((a*z[:4, :]+b*z[4:, :]).reshape(2, 2).det())

        assert pencil(x) == a*b
        assert (pencil(p)-4*h*(a*a-h*b*b)).expand() == 0
        assert sqrt(h).is_rational is False
    print("Four quadratic models: rational products agree; W has dimension 4, C dimension 1.")
    print("The rational-zero test on the pencil proves failure in each case.")


def linear():
    for d in range(2, 8):
        # Invariance under a permutation removes one coordinate per round.
        for k in [d-1, d]:
            order = list(range(1, k)) + [0] + list(range(k, d))
            g = diag(eye(d)[order, :], eye(d))
            g[d, 0] = 1
            t = matrix_test((2, 1, 1), Matrix([1, 0]), (0, 1),
                            [[eye(d)], [eye(1)], [eye(1)]], [g, eye(1), eye(1)])
            assert t.dimensions == tuple(range(d-1, d-k-1, -1))
            assert t.verify([eye(d), eye(1), eye(1)])
            assert t.equations().rows == max(0, d*(d-k)-1)
        # The action of the two matrices generates the entire matrix algebra.
        a = diag(*range(1, d+1))
        b = eye(d)[list(range(1, d)) + [0], :]
        t = matrix_test((2, 1, 1), eye(2), (0, 1),
                        [[eye(d)], [eye(1)], [eye(1)]],
                        [diag(a, b), eye(1), eye(1)])
        assert len(t.algebra) == d*d and t.equations().rows == 0
        assert t.verify([a*b, eye(1), eye(1)])
    print("Twelve descending flags through dimension 7 and six full matrix algebras checked.")

    # The nonrational maps act rationally exactly on the first summand.
    u = [diag(3, 0), diag(0, 1), zeros(2)]
    t = matrix_test((1, 1, 1), eye(1), (-1, -2, 1, 1),
                    [u, [eye(1), zeros(1), zeros(1)], [eye(1), zeros(1), zeros(1)]],
                    [eye(2), eye(1), eye(1)])
    assert t.dimensions == (1,) and t.source == Matrix([1, 0])
    for v in [eye(2), diag(-2, 7), Matrix([[2, 3], [1, 1]]), Matrix([[0, 1], [1, 0]])]:
        ok = t.verify((v, eye(1), eye(1)))
        assert ok == (t.equations()*v.vec() == zeros(1, 1)) == (v[1, 0] == 0)
    print("Cubic field: rationality, point verification and independent equations agreed.")


def weights():
    checks = 0
    for d in range(1, 26):
        j, sizes = multiplicities(d, d*d)
        mult = [x//(d*d+1) for x in sizes[1:]]
        assert j == d+1 and sum(sizes) <= 1+(d*d+1)*(2*d+1)**2*(d+1)
        # Count all decompositions by unbounded coin change, which even
        # permits arbitrarily large simultaneous drops at individual lines.
        ways = [1]+[0]*(d*max(mult))
        for weight in reversed(mult):
            for value in range(weight, len(ways)):
                ways[value] += ways[value-weight]
            for rank in range(1, d+1):
                assert ways[weight*rank] == 1
                checks += 1
    print(f"Polynomial line multiplicities: {checks} rank drops uniquely recovered.")


if __name__ == "__main__":
    quadratic()
    linear()
    weights()
