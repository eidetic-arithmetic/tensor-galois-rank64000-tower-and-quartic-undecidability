"""Check the small weight actions and the alternating-slice implementation.

Each support is a partial Latin square. We enumerate unions of orbits
under the specified common actions, with every label used at every site.
All linear ranks are computed over the rationals.
"""
from itertools import combinations, product
from sympy import Matrix, eye, diag, symbols
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

I = (0, 1, 2, 3)
T = (1, 2, 0, 3)
R = (1, 2, 3, 0)
F = (1, 0, 2, 3)
G = (0, 1, 3, 2)
D = (1, 0, 3, 2)
PAIRS = tuple(combinations(range(3), 2))


def orbits(generators):
    unseen = set(product(I, repeat=3))
    while unseen:
        todo = [min(unseen)]
        seen = set()
        while todo:
            a = todo.pop()
            if a in seen:
                continue
            seen.add(a)
            unseen.remove(a)
            todo += [tuple(g[i][a[i]] for i in range(3)) for g in generators]
        pairs = {(i, j, x[i], x[j]) for x in seen for i, j in PAIRS}
        if len(pairs) == 3*len(seen):
            yield tuple(sorted(seen)), pairs


def supports(moves, start=0, edges=(), used=frozenset()):
    if edges and all(set(s) == set(I) for s in zip(*edges)):
        yield edges
    for i in range(start, len(moves)):
        part, pairs = moves[i]
        if not (pairs & used):
            yield from supports(moves, i+1, edges+part, used | pairs)


def nullspace(edges):
    rows = [[int(x[j] == i) for j in range(3) for i in I] for x in edges]
    return DomainMatrix.from_list(rows, ZZ).nullspace().to_Matrix()


def test_actions():
    tests = {"two triangles": [(T, T, I)], "three triangles": [(T, T, T)],
             "two squares / fixed": [(R, R, I)],
             "two squares / one swap": [(R, R, F)],
             "two squares / two swaps": [(R, R, D)],
             "three squares": [(R, R, R)],
             # Pair choices aligned by the two shared characters.
             "independent swaps": [(F, F, F), (G, G, G)]}
    for name, gen in tests.items():
        covered = separated = 0
        for edges in supports(list(orbits(gen))):
            covered += 1
            K = nullspace(edges)
            sites = [K[:, i:i+4] for i in (0, 4, 8)]
            if any(len(set(zip(*s.tolist()))) != 4 for s in sites):
                continue
            separated += 1
            assert any(s.rank() == 4 for s in sites), edges
        print(name, "covered", covered, "separating", separated)

def test_slices():
    f, g, s, x, y, z = symbols('f g s x y z')
    u = Matrix([x, y, z])
    Q = diag(-f, -g, f*g)
    skew = Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    M = s*Q + skew
    assert (M.det() - s*(s*s*Q.det() + (u.T*Q*u)[0])).expand() == 0
    # Quaternions acting by left multiplication on 1, i, j, ij.
    i = Matrix([[0, f, 0, 0], [1, 0, 0, 0],
                [0, 0, 0, f], [0, 0, 1, 0]])
    j = Matrix([[0, 0, g, 0], [0, 0, 0, -g],
                [1, 0, 0, 0], [0, -1, 0, 0]])
    assert i*i == f*eye(4) and j*j == g*eye(4) and i*j == -j*i
    pure = x*i + y*j + z*i*j
    assert (pure*pure + (u.T*Q*u)[0]*eye(4)).expand().is_zero_matrix
    print("Symbolic determinant and pure quaternion norm verified.")


if __name__ == "__main__":
    test_slices()
    test_actions()
