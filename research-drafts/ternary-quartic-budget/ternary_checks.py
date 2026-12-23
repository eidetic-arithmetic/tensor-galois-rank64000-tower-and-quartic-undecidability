"""Exact checks for the normal forms in dossiers/ternary-budget.md.

Use Python 3 with sympy. This checks model calculations, not arbitrary inputs.
"""

from sympy import Matrix, Poly, QQ, Rational, diff, expand, resultant, symbols

x, y, z, t = symbols("x y z t")
variables = (x, y, z)
quartics = [x**i * y**j * z**(4-i-j) for i in range(5) for j in range(5-i)]
e1, e2, e3, e4 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def row(point, *directions):
    return [diff(f, *directions).subs(dict(zip(variables, point))) for f in quartics]


def column(f):
    return Matrix([Poly(f, *variables).coeff_monomial(m) for m in quartics])


def check_space(rows, basis):
    conditions = Matrix(rows)
    cols = Matrix.hstack(*(column(b) for b in basis))
    assert cols.rank() == len(basis) == len(quartics) - conditions.rank()
    assert (conditions * cols).is_zero_matrix


def check_fields():
    for c, odd in [(1, 3), (-1, 7)]:
        f = t**4 - t + c
        assert Poly(f, t, modulus=2).is_irreducible
        factors = Poly(f, t, modulus=odd).factor_list()[1]
        assert sorted((g.degree(), m) for g, m in factors) == [(1, 1), (3, 1)]
        p = Poly(f, t, domain=QQ)
        assert p.count_roots() == (0 if c == 1 else 2)
        if c == -1:
            assert p.count_roots(Rational(6, 5), Rational(5, 4)) == 1
            assert p.count_roots(Rational(-3, 4), Rational(-7, 10)) == 1
        else:
            form = x**4 + x*y**3 + y**4 - 3*x**2*y*z - 4*x*y**2*z
            form += 2*x**2*z**2 + x*z**3 + y*z**3 + z**4
            assert expand(resultant(f, x + t*y + t**2*z, t) - form) == 0


def main():
    assert __debug__
    singular = {q: [row(q, v) for v in variables] for q in (e1, e2, e3, e4)}
    # At the first and second vertices the repeated tangents are respectively
    # y=0 and x=0. The last equation there kills the pure tangent cubic.
    check_space(singular[e1] + singular[e2]
                + [row(e1, y, z), row(e1, z, z), row(e1, z, z, z)]
                + [row(e2, x, z), row(e2, z, z), row(e2, z, z, z)],
                [x**2*y**2, x*y*z**2, z**4])
    a, b = x*y - y*z, y*z - x*z
    check_space(sum(singular.values(), []), [a*a, a*b, b*b])
    check_fields()
    print("Two 3-dimensional quartic spaces and both S4 examples checked.")


if __name__ == "__main__":
    main()
