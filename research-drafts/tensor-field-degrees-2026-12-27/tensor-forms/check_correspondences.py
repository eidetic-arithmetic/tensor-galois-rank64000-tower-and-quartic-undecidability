"""Replay the integral tests in Tensor-Connected. Python 3.11+ and SymPy."""
from itertools import permutations, combinations, product
from random import Random
from math import gcd
from collections import Counter
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import correspondences as c
from trace_groups import all_subgroups, compose


def validate(xs, y, r, matrices, row=1):
    assert len(xs) == len(r) == len(matrices)
    for X, a, M in zip(xs, r, matrices):
        assert len(M) == len(y[0]) and all(len(u) == len(X[0]) for u in M)
        assert all(type(z) is int for u in M for z in u)
        assert all(sum(col) == a for col in zip(*M))
        assert all(M[y1][x1] == M[y2][x2] for g, h in zip(X, y)
                   for x1, x2 in enumerate(g) for y1, y2 in enumerate(h))
    assert all(sum(sum(M[j]) for M in matrices) == row for j in range(len(y[0])))


def hnf_compare(xs, y, r, row):
    # Direct equations on each individual letter, with no graph reduction.
    m, n = len(y[0]), sum(len(X[0]) for X in xs)
    rhs = Matrix([a for a, X in zip(r, xs) for _ in X[0]]+[row]*m)
    start, all_cols = 0, []
    for X in xs:
        unseen = set(product(range(len(X[0])), range(m)))
        while unseen:
            seed = unseen.pop()
            queue = [seed]
            column = [0]*(m+n)
            for i, j in queue:
                column[start+i] += 1
                column[n+j] += 1
                for g, h in zip(X, y):
                    point = (g[i], h[j])
                    if point in unseen:
                        unseen.remove(point)
                        queue.append(point)
            all_cols.append(column)
        start += len(X[0])
    A = Matrix(all_cols).T
    return hermite_normal_form(A) == hermite_normal_form(A.row_join(rhs))


def random_tests():
    rng = Random(813352)
    tally = Counter()
    for _ in range(1500):
        m = rng.randrange(1, 8)
        n = [rng.randrange(1, 7) for _ in range(rng.randrange(1, 4))]
        k = rng.randrange(1, 4)
        def sample(d):
            return tuple(tuple(rng.sample(range(d), d)) for _ in range(k))
        xs = [sample(a) for a in n]
        y = sample(m)
        z = [rng.randrange(-6, 7) for _ in n]
        factor = m//gcd(sum(a*b for a, b in zip(n, z)), m)
        r = [factor*v for v in z]
        row = sum(a*b for a, b in zip(n, r))//m
        ans = c.correspondence(xs, y, r, row)
        assert (ans is not None) == hnf_compare(xs, y, r, row)
        if ans is not None:
            validate(xs, y, r, ans, row)
        tally[ans is not None] += 1
    print("Graph vs letter HNF:", sum(tally.values()), "agreements,", tally[True],
          "feasible,", tally[False], "infeasible.")


def action_on_subsets(X, subsets):
    subsets = tuple(map(frozenset, subsets))
    return tuple(tuple(subsets.index(frozenset(g[i] for i in B)) for B in subsets)
                 for g in X)


def six_action(X):
    O = c.pieces(X)
    if any(len(o) % 2 for o in O):
        return "odd", c.trivial(8, len(X))
    if len(O) > 1:
        return "products", action_on_subsets(X, product(*O))
    for size in [2, 3]:
        blocks = tuple(c.orbits([frozenset(t) for t in combinations(range(6), size)],
                       [lambda t, g=g: frozenset(g[i] for i in t) for g in X]))
        for partition in blocks:
            if len(partition)*size == len(set.union(*(set(b) for b in partition))) == 6:
                if size == 2:
                    return "pairs", action_on_subsets(X, product(*partition))
                return "triples", c.disjoint_sum([action_on_subsets(X, partition)]*4)
    return "primitive", None


def six():
    letters = list(permutations(range(6)))
    ids = {a: i for i, a in enumerate(letters)}
    table = [[ids[compose(a,b)] for b in letters] for a in letters]
    inv = [t.index(0) for t in table]
    conj = [[table[table[g][h]][inv[g]] for h in range(720)] for g in range(720)]
    groups = all_subgroups(table, conj)
    primitive = []
    counts = Counter()
    for G, gens in groups.items():
        X = tuple(letters[i] for i in gens) or c.trivial(6)
        kind, Y = six_action(X)
        counts[kind] += 1
        if kind == "primitive":
            primitive.append(G)
            continue
        M = c.correspondence([X], Y, [4], 3)
        validate([X], Y, [4], M, 3)
        Z = tuple(tuple((i+1+j) % 10 for i in range(10)) for j in range(len(X)))
        direct = [[[-3*t for t in row] for row in M[0]], [[1]*10 for _ in range(8)]]
        validate([X, Z], Y, (-12, 8), direct)
        validate([X, Z], Y, (-12, 8), c.correspondence([X, Z], Y, (-12, 8)))
    assert len(groups) == 1455 and len(primitive) == 14
    # Each primitive subgroup contains a conjugate of the same transitive A5.
    small = min(primitive, key=len)
    assert len(small) == 60
    conjugates = {frozenset(row[i] for i in small) for row in conj}
    assert all(any(K <= H for K in conjugates) for H in primitive)
    X = tuple(letters[i] for i in groups[small])
    tests = list(c.targets([X], 8))
    assert {tuple(sorted(map(len,c.pieces(y)))) for y in tests} == {
        (1,)*8, (1,1,1,5), (1,1,6)}
    assert all(c.correspondence([X], y, [4], 3) is None for y in tests)
    print("S6 subgroups:", len(groups), dict(sorted(counts.items())))
    print("All 1441 nonprimitive cases verified entrywise. Primitive obstruction:",
          len(conjugates), "conjugate subgroups of order 60,", len(tests), "target types.")


def wreath(p, ell):
    n = p*ell
    return (tuple(i + (1 if i < p-1 else 1-p if i == p-1 else 0) for i in range(n)),
            tuple((i+p) % n for i in range(n)))


def sharp():
    for p, ell in [(2,3),(2,5),(3,2),(3,5),(5,2),(5,3),(7,2)]:
        X = wreath(p, ell)
        Y = action_on_subsets(X, product(*(range(p*i, p*(i+1)) for i in range(ell))))
        validate([X], Y, [p**(ell-1)], c.correspondence([X], Y, [p**(ell-1)], ell), ell)
        if p**ell*ell <= 200:
            admissible = []
            for Z in c.coset_types([X], p**ell*ell):
                # A row protected by a p-Sylow fixing a letter is necessary.
                pair_gcd = gcd(*(len(o) for o in c.pairs(X,Z,range(p*ell),range(len(Z[0])))))
                d = len(Z[0])
                if (pair_gcd//d) % p:
                    assert d % (p*ell) == 0 or d % (p**ell) == 0
                    admissible.append(d)
            assert p*ell in admissible and p**ell in admissible
            print("Wreath", (p,ell), "eligible orbit sizes:", sorted(set(admissible)))
    print("Verified seven wreath selection matrices.")
    X = wreath(2,3)
    Xs = (X, (tuple(range(8)), tuple((i+1)%8 for i in range(8))))
    for d in [1, 2, 3, 4, 5, 6, 7, 8, 10]:
        ans = c.solve([Xs], d)
        assert (ans is not None) == (d in [6, 8])
        if ans:
            r, [(Y, M)] = ans
            validate(Xs, Y, r, M)
    print("Joint local system for (6,8) rejects every missing positive multiple of 2.")


def shared_coefficients():
    A = ((1,0), (0,1))
    B = ((0,1), (1,0))
    sites = [(c.disjoint_sum([A]*3), c.disjoint_sum([A]*4+[B])),
             (c.disjoint_sum([A]*2+[B]), c.disjoint_sum([A]*5))]
    for Xs in sites:
        r, [(Y, M)] = c.solve([Xs], 2)
        validate(Xs, Y, r, M)
    assert c.solve(sites, 2) is None
    print("Degree 2 passes at the two places separately and fails together.")


if __name__ == "__main__":
    random_tests()
    six()
    sharp()
    shared_coefficients()
