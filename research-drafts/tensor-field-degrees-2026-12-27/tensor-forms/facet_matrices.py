"""Exact linear part of the one-facet test, Tensor-Cancellation §§16–17.

The base is Q.  A field element is in the power basis of an explicitly
given simple extension.  A tuple u_i is specified by a list of coefficient
matrices per site, in increasing powers of the generator.  Pad with zeros.
The columns of P form a basis of the multiplier's flattening image.
All tensor coordinates are in lexicographic order (last index fastest).
This constructs W, the image uW and its prescribed endomorphism algebra.
It verifies proposed rational maps. It does not solve the torsor problem.
"""

from dataclasses import dataclass
from itertools import product
from math import prod
from operator import index

from sympy import Matrix, Poly, QQ, Symbol, eye, kronecker_product as kron, zeros


def _matrix(a):
    a = Matrix(a)
    if not a.rows or not a.cols or not all(x.is_Rational for x in a):
        raise ValueError("expected a nonempty matrix over Q")
    return a


def _square(a, n):
    a = _matrix(a)
    if a.shape != (n, n) or not a.det():
        raise ValueError("expected an invertible matrix of the given size")
    return a


def _kernel(a):
    basis = a.nullspace()
    return Matrix.hstack(*basis) if basis else zeros(a.cols, 0)


def _coordinates(v):
    """Return a left inverse of a full column matrix."""
    piv = v.T.rref()[1]
    if len(piv) != v.cols:
        raise ValueError("dependent columns")
    select = eye(v.rows)[list(piv), :]
    return (select * v).inv() * select


def _algebra(gens, d):
    """Basis of all words in gens, including the empty word."""
    if not d:
        return ()
    basis = [eye(d)]
    columns = basis[0].vec()
    for a in basis:  # extend the queue as independent words appear
        for b in gens:
            c = a * b
            test = columns.row_join(c.vec())
            if test.rank() > len(basis):
                basis.append(c)
                columns = test
                if len(basis) == d*d:
                    return tuple(basis)
    return tuple(basis)


def _field(modulus):
    """Companion matrix in 1, theta, ..., theta^(r-1)."""
    x = Symbol("x")
    a = tuple(modulus)
    if len(a) < 2 or a[-1] != 1 or not all(
            q.is_Rational for q in Matrix(a)):
        raise ValueError("expected a monic polynomial, constant term first")
    f = Poly.from_list(list(reversed(a)), gens=x, domain=QQ)
    if not f.is_irreducible:
        raise ValueError("the modulus must be irreducible over Q")
    n = f.degree()
    c = zeros(n)
    for i in range(n-1):
        c[i+1, i] = 1
    c[:, -1] = -Matrix(a[:-1])
    return c


def _over_field(c, u):
    n = c.rows
    current = eye(n)
    size = 1
    dims = []
    for site in u:
        site = [_matrix(a) for a in site]
        if len(site) != n:
            raise ValueError("expected one matrix per power of the generator")
        d = site[0].rows
        if any(a.shape != (d, d) for a in site):
            raise ValueError("all coefficient matrices must be square of the same size")
        size *= d
        value = zeros(n*size)
        for i, a in enumerate(site):
            value += kron(c**i, eye(size//d), a)
        current = kron(current, eye(d)) * value
        dims.append(d)
    if not dims or not current.det():
        raise ValueError("invalid extension-field site tuple")
    return tuple(dims), current


def _unshuffle(m, d, matrices):
    """Reorder (M_1 V_1)...(M_r V_r) as (M_1...M_r)(V_1...V_r)."""
    perm = []
    for x in product(*(range(n) for n in m)):
        for y in product(*(range(n) for n in d)):
            k = 0
            for i, j, a, b in zip(x, y, m, d):
                k = (k*a + i)*b + j
            perm.append(k)
    return kron(*matrices).extract(perm, perm)


def multiplicities(d, c):
    """Return dim J and the tuple (1, dim K_1,...,dim K_m) from Lemma 17.2."""
    d, c = index(d), index(c)
    if d < 1 or not 1 <= c <= d*d:
        raise ValueError("invalid dimensions")
    m = 2*d + 1
    return d+1, (1,) + tuple((c+1)*(m*d+a) for a in range(1, m+1))


@dataclass
class MatrixTest:
    sizes: tuple
    source: Matrix
    target: Matrix
    generators: tuple
    algebra: tuple
    dimensions: tuple

    def verify(self, maps):
        """Check the proposed solution of the matrix test by the action on all of W."""
        if len(maps) != len(self.sizes):
            raise ValueError("wrong number of rational maps")
        w = kron(*[_square(a, n) for a, n in zip(maps, self.sizes)])
        if not self.source.cols:
            return True
        cols = [(self.target * b).vec() for b in self.algebra]
        return Matrix.hstack(*cols, (w*self.source).vec()).rank() == len(cols)

    def equations(self):
        """Independent linear tests on the entries of the product w.

        For a tuple of invertible rational maps, the only equations are
        equations() * kron(*maps).vec() = 0.  Substitution yields the
        polynomial equations of the torsor in the individual site maps.
        """
        n = self.source.rows
        if not self.source.cols:
            return zeros(0, n*n)
        a = Matrix.hstack(*[(self.target * b).vec() for b in self.algebra])
        return _kernel(a.T).T * kron(self.source.T, eye(n))


def matrix_test(m, p, modulus, u, g):
    """Build the invariant space and algebra of a specified facet test.

    m records the dimensions of the multiplier at the facet. Each g_i
    is rational on the corresponding M_i tensor V_i. For L = Q use
    modulus = (0, 1) with u_i given by a length-one list.
    """
    m = tuple(map(index, m))
    if not m or min(m) < 1 or len(m) != len(u) or len(m) != len(g):
        raise ValueError("expected one dimension and two maps per site")
    p = _matrix(p)
    if p.rows != prod(m) or p.rank() != p.cols:
        raise ValueError("expected a full column flattening of the indicated height")
    c = _field(modulus)
    d, value = _over_field(c, u)
    n, deg = prod(d), c.rows
    gs = [_square(a, b*t) for a, b, t in zip(g, m, d)]
    # The first n columns give u and u^(-1) on the base-field subspace.
    inverse = value.inv()[:, :n]
    v = value[:, :n]
    frame = Matrix.hstack(p, eye(p.rows))
    frame = frame[:, list(frame.rref()[1])]
    action = kron(frame.inv(), eye(n)) * _unshuffle(m, d, gs) * kron(p, eye(n))
    interior, exterior = {}, [v[n:, :]]
    for i in range(p.rows):
        for j in range(p.cols):
            column = inverse * action[i*n:(i+1)*n, j*n:(j+1)*n]
            for t in range(deg):
                entry = column[t*n:(t+1)*n, :]
                if i < p.cols:
                    if not entry.is_zero_matrix:
                        interior[tuple(entry)] = entry
                elif not entry.is_zero_matrix:
                    exterior.append(entry)
    w = _kernel(Matrix.vstack(*exterior))
    dims = [w.cols]
    while w.cols:
        vanish = _kernel(w.T).T
        stack = [vanish * t * w for t in interior.values()]
        if not stack:
            break
        sub = _kernel(Matrix.vstack(*stack))
        if sub.cols == w.cols:
            break
        w = w * sub
        dims.append(w.cols)
    gens = ()
    if w.cols:
        coordinates = _coordinates(w)
        gens = tuple(coordinates * t * w for t in interior.values())
    return MatrixTest(d, w, v[:n, :]*w, gens, _algebra(gens, w.cols), tuple(dims))
