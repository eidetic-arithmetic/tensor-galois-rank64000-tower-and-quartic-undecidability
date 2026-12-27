"""Exact incidence, cochain, and one-dimensional scalar-array checks."""

from itertools import combinations, product

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def require(condition, description):
    if not condition:
        raise AssertionError(description)


class Diagram:
    def __init__(self, edges):
        self.edges = dict(edges)
        self.sites = tuple(range(len(next(iter(self.edges.values())))))
        self.vertices = tuple((i, v) for i in self.sites
                              for v in sorted({edge[i] for edge in self.edges.values()}))
        self.vertex_index = {v: i for i, v in enumerate(self.vertices)}
        self.d1 = sp.Matrix([[int(edge[i] == v) for i, v in self.vertices] for edge in self.edges.values()])
        self.pairs = {}
        columns = []
        for i, j in combinations(self.sites, 2):
            self.pairs[i, j] = self.components((i, j))
            for component in sorted(set(self.pairs[i, j].values())):
                support = {k: {self.edges[e][k] for e in self.edges if self.pairs[i, j][e] == component} for k in (i, j)}
                columns.append(((i, j, component), tuple((1 if k == j else -1) if k in support and v in support[k] else 0
                                                         for k, v in self.vertices)))
        self.column_names = tuple(name for name, _ in columns)
        self.d2 = sp.Matrix([column for _, column in columns]).T
        require(self.d1 * self.d2 == sp.zeros(len(self.edges), self.d2.cols), "signed incidence is a complex")

    def components(self, sites):
        by_vertex = {(i, self.edges[e][i]): set() for i in sites for e in self.edges}
        for id, edge in self.edges.items():
            for i in sites:
                by_vertex[i, edge[i]].add(id)
        assigned = {}
        for id in sorted(self.edges):
            if id in assigned:
                continue
            assigned[id] = id
            queue = [id]
            for e in queue:
                for i in sites:
                    for neighbor in sorted(by_vertex[i, self.edges[e][i]]):
                        if neighbor not in assigned:
                            assigned[neighbor] = id
                            queue.append(neighbor)
        return assigned

    def check_separation(self):
        require(len(set(self.edges.values())) == len(self.edges), "no repeated edge tuples")
        require(all(sum(a != b for a, b in zip(left, right)) >= 3
                    for left, right in combinations(self.edges.values(), 2)), "distance at least three")
        triples = {I: self.components(I) for I in combinations(self.sites, 3)}
        vertex_readings = {}
        for i, vertex in self.vertices:
            profiles = {tuple(c[e] for I, c in triples.items() if i in I)
                        for e, edge in self.edges.items() if edge[i] == vertex}
            require(len(profiles) == 1, "the actual triple components are well-defined at a vertex")
            vertex_readings[i, vertex] = profiles.pop()
        require(all(len(readings) == len(set(readings)) for readings in
                    ([p for (j, _), p in vertex_readings.items() if i == j] for i in self.sites)),
                "actual triple readings distinguish every pair of vertices at each site")

    def involution(self, move_edge):
        vertices = {}
        pairs = {}
        for e, edge in self.edges.items():
            new = self.edges[move_edge(e)]
            for i in self.sites:
                require(vertices.setdefault((i, edge[i]), (i, new[i])) == (i, new[i]), "edge action descends at vertices")
            for (i, j), components in self.pairs.items():
                key = i, j, components[e]
                image = i, j, components[move_edge(e)]
                require(pairs.setdefault(key, image) == image, "edge action descends at pair components")
        v = permutation_matrix(self.vertices, vertices)
        p = permutation_matrix(self.column_names, pairs)
        require(v**2 == sp.eye(v.rows) and p**2 == sp.eye(p.rows) and v * self.d2 == self.d2 * p,
                "both involutions commute with the boundary")
        return v, p


def permutation_matrix(items, permutation):
    return sp.Matrix([[int(a == permutation[b]) for b in items] for a in items])


def smith(matrix):
    return tuple(m.to_Matrix() for m in smith_normal_decomp(DomainMatrix.from_Matrix(matrix).convert_to(sp.ZZ)))


def rank_from_diagonal(matrix):
    return sum(bool(matrix[i, i]) for i in range(min(matrix.shape)))


def phases(matrix, target):
    """Solve integer-coefficient equations over rational phases modulo two."""
    diagonal, left, right = smith(matrix)
    after = left * target
    rank = rank_from_diagonal(diagonal)
    if any(value % 2 for value in after[rank:]):
        return None
    y = sp.zeros(matrix.cols, 1)
    for i in range(rank):
        y[i] = after[i] / diagonal[i, i]
    result = right * y
    require(all(v % 2 == 0 for v in matrix * result - target), "exact phase solution")
    return result


def mod_two(vector):
    return vector.applyfunc(lambda x: x % 2)


def binary_kernel(matrix):
    diagonal, _, right = smith(matrix)
    for i in range(matrix.cols):
        if i >= diagonal.rows or diagonal[i, i] % 2 == 0:
            yield mod_two(right[:, i])


def bits(entries, chosen):
    return sp.Matrix([int(x in chosen) for x in entries])


def exponent_products(matrix, entries):
    return tuple(sp.simplify(sp.prod(x**int(k) for x, k in zip(entries, row))) for row in matrix.tolist())


def check_twelve_edge_example():
    labels = (0, 1, 2, 3, 4, 7, 9, 10, 12, 13, 14, 15)
    diagram = Diagram({e: tuple(e & ~(1 << i) for i in range(4)) for e in labels})
    diagram.check_separation()
    s, t = diagram.involution(lambda x: x ^ 3)
    v_entries = {(0, 1, 4): 1, (0, 1, 9): -2, (0, 1, 10): -1, (0, 1, 12): -1,
                 (0, 2, 0): -1, (0, 2, 9): 1, (0, 2, 10): 1, (0, 3, 0): 1,
                 (1, 2, 0): 1, (1, 2, 9): -2, (1, 3, 0): -1}
    require(v_entries.keys() <= set(diagram.column_names), "all eleven of the certificate's pair components exist")
    v = sp.Matrix([v_entries.get(key, 0) for key in diagram.column_names])
    d = diagram.d2
    lam = d * v
    nonzero = {(1, 13): 1, (1, 12): -1, (2, 2): 1, (2, 8): 1, (2, 10): 1, (2, 1): -1,
               (2, 9): -1, (2, 11): -1, (3, 1): 1, (3, 2): -1}
    require(lam == sp.Matrix([nonzero.get(key, 0) for key in diagram.vertices]) and s * lam == -lam,
            "displayed anti-invariant vector is recovered from actual incidence")
    ell = bits(diagram.vertices, {(0, 4), (1, 4), (2, 1), (3, 5)}).T
    r = ell * (sp.eye(s.rows) + s)
    require(r * d == sp.zeros(1, d.cols) and (ell * lam)[0] == -1, "the parity functional annihilates the entire lattice image")

    h = mod_two(v)
    defect = mod_two(h + t * h)
    require(any(defect) and not any(mod_two(d * defect)) and t * defect == defect,
            "the explicit defect is a normalized sign two-cocycle in Z2")
    pair_contract = d.col_join(sp.eye(t.rows) - t)
    impossible = sp.zeros(d.rows, 1).col_join(defect)
    require(phases(pair_contract, impossible) is None, "no complex Z2-cochain can trivialize the defect over R")
    require(phases(pair_contract, sp.zeros(pair_contract.rows, 1)) is not None,
            "the same arithmetic test distinguishes the zero cocycle")
    # Unit magnitudes can be dropped from any solution of the phase equations.
    # Thus checking these equations over rational phases suffices even for complex solutions.
    minus = bits(diagram.vertices, {(0, 8), (0, 10), (1, 12), (2, 1), (2, 8), (2, 10), (3, 1)})
    scalar = mod_two(d * h)
    require(not any(mod_two(diagram.d1 * minus)) and mod_two((sp.eye(s.rows) + s) * minus) == scalar,
            "literal vertex signs exhibit a coboundary in Z1")
    scalar_contract = (sp.eye(s.rows) + s).col_join(diagram.d1)
    require(phases(scalar_contract, scalar.col_join(sp.zeros(diagram.d1.rows, 1))) is not None,
            "independent Smith test sees triviality at the scalar step")

    # Change the solving cochain by a T2-coboundary and change the cocycle representative in Z2.
    change = bits(diagram.column_names, {(0, 1, 4)})
    changed_h = mod_two(h + (sp.eye(t.rows) + t) * change)
    require(mod_two(changed_h + t * changed_h) == defect, "changing the solving cochain preserves its defect")
    scalar_change = mod_two(d * change)
    require(mod_two((sp.eye(s.rows) + s) * (minus + scalar_change)) == mod_two(d * changed_h)
            and not any(mod_two(diagram.d1 * scalar_change)), "the same scalar class with a different coboundary")
    # Its nonzero orbit sum gives a genuinely different Z2 representative.
    z1 = next((w for w in binary_kernel(d) if any(mod_two(w + t * w))), None)
    require(z1 is not None and not any(mod_two(d * z1)), "a sign cochain in Z2 changes the representative")
    other_defect = mod_two(defect + z1 + t * z1)
    require(other_defect != defect and phases(pair_contract, sp.zeros(d.rows, 1).col_join(other_defect)) is None,
            "a changed representative remains nonzero in Z2 cohomology")
    require(mod_two(d * (h + z1)) == scalar, "changing the Z2 representative preserves the scalar test")

    # With the adjusted matrix cocycle trivial, descent on a vertex line is (-1)^scalar[v].
    # Multiplying its standard basis by i on a negative line gives a real basis after this descent.
    # For this cocycle, (-1)^minus equally gives a comparison with the split descent.
    split_to_twist = tuple((-1)**int(a) for a in minus)
    require(exponent_products(diagram.d1, split_to_twist) == (1,) * len(labels),
            "the comparison fixes all actual edge coefficients at pair degrees one")
    derived_action = tuple((-1)**int(a) for a in scalar)
    require(all(derived_action[i] * split_to_twist[i] == split_to_twist[next(j for j, x in enumerate(s.row(i)) if x)]
                for i in range(len(diagram.vertices))), "the comparison intertwines the two rank-one semilinear actions")

    # Recover the entire primary cohomology kernel from the saturated d2 image.
    diagonal, left, _ = smith(d)
    rank = rank_from_diagonal(diagonal)
    lattice = left.inv()[:, :rank]
    involution = (left * s * lattice)[:rank, :]
    anti_diagonal, _, coordinates = smith(sp.eye(rank) + involution)
    anti_start = rank_from_diagonal(anti_diagonal)
    anti_basis = coordinates[:, anti_start:]
    differences = (coordinates.inv() * (sp.eye(rank) - involution))[anti_start:, :]
    quotient, quotient_left, _ = smith(differences)
    invariants = tuple(quotient[i, i] for i in range(anti_basis.cols))
    require(rank == 19 and invariants == (1,) * 9 + (2,), "the whole primary kernel over R has order two")
    primary_representative = [0] * (anti_basis.cols - 1) + [1]
    generator = lattice * anti_basis * quotient_left.inv() * sp.Matrix(primary_representative)
    require(phases(scalar_contract, generator.col_join(sp.zeros(diagram.d1.rows, 1))) is not None,
            "the full primary kernel is the scalar equality kernel")
    print("Twelve-edge diagram: actual triple separation, 32 vertices and 26 pair components verified.")
    print("The sign defect is nonzero over R, including after changing its representative, but the scalar class is zero.")
    print("Literal vertex signs compare all 12 rank-one edge tensors; the full kernel of u_Q has order two.")


def check_adversarial_rank_one():
    # Three bundles of three sites, with an even-parity support on the bundle bits.
    digits = (tuple(bits) for bits in product((0, 1), repeat=3) if sum(bits) % 2 == 0)
    diagram = Diagram({i: tuple(bit for bit in values for _ in range(3)) for i, values in enumerate(digits)})
    diagram.check_separation()
    require(diagram.d1.rank() == 4, "the geometric scalar image is the full edge torus")
    by_bundle = tuple(diagram.vertex_index[i, v] for i, v in diagram.vertices if i % 3 == 0)
    reduced = diagram.d1[:, list(by_bundle)]
    require(all(tuple(diagram.d1[:, j]) in {tuple(reduced[:, i]) for i in range(reduced.cols)}
                for j in range(diagram.d1.cols)), "sign contributions of all sites in a bundle coincide")
    realize = {}
    for v in product((0, 1), repeat=reduced.cols):
        signs = tuple(int(a) for a in mod_two(reduced * sp.Matrix(v)))
        realize.setdefault(signs, v)
    require(set(realize) == {signs for signs in product((0, 1), repeat=4) if sum(signs) % 2 == 0},
            "every even sign pattern and no odd sign pattern comes from real vertex scalars")
    geometric = ((1, -sp.I), (1, -sp.I), (-1, sp.I))
    vertices = tuple(geometric[i // 3][v] if i % 3 == 0 else 1 for i, v in diagram.vertices)
    require(exponent_products(diagram.d1, vertices) == (-1, 1, 1, 1),
            "the inequivalent real array still splits over C at all pair sizes one")
    for pattern in product((0, 1), repeat=4):
        require(phases(diagram.d1, sp.Matrix(pattern)) is not None, "direct phases solve every geometric sign comparison")
    # Magnitudes add no obstruction: the logarithmic system is surjective because d1 has row rank four.
    print("Nine-site rank-one adversary: 8 of 16 sign lists glue over R; all 16 glue over C.")
    print("A single negative edge is geometrically split and has pair sizes one, but fails scalar gluing over R.")


def main():
    check_twelve_edge_example()
    check_adversarial_rank_one()
    print("All scalar path checks passed.")


if __name__ == "__main__":
    main()
