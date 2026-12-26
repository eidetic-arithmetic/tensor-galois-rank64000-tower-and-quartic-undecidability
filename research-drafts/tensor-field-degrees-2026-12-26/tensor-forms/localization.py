"""Integral boundary computation for a marked shared-index diagram.

Requires SymPy 1.14. The high-level API accepts label dictionaries
{support_tuple: alphabet_size}, plus actions on the digits containing
each triple or quadruple. Global and local groups are given by generators.
"""
from itertools import combinations, product
from math import gcd
from sympy import zeros, ZZ
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def intersection(A, B):
    """Column lattice intersection by a unimodular integer kernel."""
    if A.rows != B.rows:
        raise ValueError("lattices must use the same ambient coordinates")
    if not A.cols or not B.cols:
        return zeros(A.rows, 0)
    if A == B:
        return A
    joint = A.row_join(-B)
    d, _, v = smith_normal_decomp(DomainMatrix.from_Matrix(joint).convert_to(ZZ))
    rank = sum(int(z != 0) for z in d.to_Matrix().diagonal())
    return hnf(A*v.to_Matrix()[:A.cols, rank:])


def invariant_factors(small, large):
    """Elementary presentation of large/small, both input lattices by columns."""
    if not large.cols:
        if small.cols:
            raise ValueError("nonzero subgroup in a zero lattice")
        return ()
    coords, parameters = large.gauss_jordan_solve(small)
    if parameters.rows or any(not z.is_Integer for z in coords):
        raise ValueError("not a sublattice in the specified basis")
    diag = smith_normal_form(coords, domain=ZZ).diagonal()
    if len(diag) < large.cols or 0 in diag:
        raise ValueError("index is not finite; check the supplied subgroups")
    return tuple(abs(int(z)) for z in diag if abs(z) > 1)


def orbit_sums(n, generators):
    seen = set()
    orbits = []
    for p in generators:
        if sorted(p) != list(range(n)):
            raise ValueError("a generator is not a permutation")
    for i in range(n):
        if i in seen:
            continue
        todo = [i]
        seen.add(i)
        for j in todo:
            for p in generators:
                if p[j] not in seen:
                    seen.add(p[j])
                    todo.append(p[j])
        orbits.append(todo)
    out = zeros(n, len(orbits))
    for j, orbit in enumerate(orbits):
        for i in orbit:
            out[i, j] = 1
    return out


def kernel(boundary, global_group, local_groups):
    """Theorem 1.1. Each generator is a pair of permutations at levels 3,4."""
    cache = set()

    def matrices(group):
        for p, q in group:
            if boundary.extract(q,p) != boundary:
                raise ValueError("action does not respect the boundary")
        b = hnf(boundary*orbit_sums(boundary.cols, [p for p,q in group]))
        return b, orbit_sums(boundary.rows, [q for p,q in group])

    B, fixed = matrices(global_group)
    # Include the trivial subgroup to enforce the integral image.
    answer = intersection(fixed, hnf(boundary))
    for group in local_groups:
        bd, _ = matrices(group)
        key = (bd.shape, tuple(bd))
        if key not in cache:
            answer = intersection(answer, bd)
            cache.add(key)
    return invariant_factors(B, answer)


class Diagram:
    """Build the geometric boundary. Sites are numbered from zero."""
    def __init__(self, n, labels):
        self.labels = dict(sorted(labels.items()))
        if any(m < 1 or len(H) < 3 or tuple(sorted(set(H))) != H or
               min(H) < 0 or max(H) >= n for H,m in labels.items()):
            raise ValueError("invalid higher label")
        self.keys = {F: tuple(H for H in self.labels if set(F) <= set(H))
                     for k in [3, 4] for F in combinations(range(n), k)}
        self.bases = {}
        for k in [3,4]:
            self.bases[k] = [(F, x) for F, names in self.keys.items() if len(F) == k
                             for x in product(*(range(labels[H]) for H in names))]
        self.index = {k: {v:i for i,v in enumerate(base)} for k,base in self.bases.items()}
        triples, quads = self.bases[3], self.bases[4]
        d = zeros(len(quads), len(triples))
        for j,(F,x) in enumerate(triples):
            digits = dict(zip(self.keys[F], x))
            for i in range(n):
                if i in F:
                    continue
                J = tuple(sorted(F+(i,)))
                y = tuple(digits[H] for H in self.keys[J])
                d[self.index[4][J,y], j] = (-1)**J.index(i)
        self.boundary = d

    def action(self, function):
        """function(H, digits) may use the digit on H and on strict supersets."""
        def perm(k):
            def move(F,x):
                digits = dict(zip(self.keys[F],x))
                y = tuple(function(H, {G:z for G,z in digits.items() if set(H) <= set(G)})
                          for H in self.keys[F])
                return self.index[k][F,y]
            return [move(F,x) for F,x in self.bases[k]]
        return perm(3), perm(4)

    def translation(self, shifts):
        return self.action(lambda H, x: (x[H]+shifts.get(H,0)) % self.labels[H])


def directions(m):
    """One primitive character per kernel over Z/m, including composite m."""
    seen = set()
    for a,b in product(range(m), repeat=2):
        if gcd(a,b,m) == 1 and (a,b) not in seen:
            yield a,b
            seen.update(((a*t)%m,(b*t)%m) for t in range(m) if gcd(m,t) == 1)


def sphere(count):
    if count < 4 or count % 2:
        raise ValueError("a triangulated sphere needs an even face count >= 4")
    faces = list(combinations(range(4),3))
    n = 4
    while len(faces) < count:
        F = faces.pop(0)
        faces.extend((i,j,n) for i,j in combinations(F,2))
        n += 1
    return n, sorted(faces)


def sphere_kernel(m, assigned=None):
    """Use all primitive cyclic subgroups. Other cyclic subgroups are contained."""
    chars = list(directions(m))
    if assigned is None:
        assigned = chars + [chars[0]]*(len(chars)%2)
    n, faces = sphere(len(assigned))
    d = Diagram(n, {F:m for F in faces})
    def act(a,b):
        return d.translation({F:a*x+b*y for F,(x,y) in zip(faces, assigned)})
    return kernel(d.boundary, [act(1,0),act(0,1)], [[act(a,b)] for a,b in chars])


if __name__ == "__main__":
    for m in [2,3,4,5,6,7,8,9]:
        answer = sphere_kernel(m)
        print("modulus", m, "directions", len(list(directions(m))), "kernel factors", answer)
        assert answer == (m,)
