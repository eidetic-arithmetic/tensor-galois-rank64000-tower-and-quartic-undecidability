"""Finite checks of the three realizations of the relative restriction."""
from fractions import Fraction
from itertools import permutations, product
from math import prod

colors = range(4)


def rank(rows):
    """Sparse elimination over Q."""
    pivots = {}
    for raw in rows:
        row = {i: Fraction(x) for i, x in raw.items() if x}
        while row:
            j = min(row)
            if j not in pivots:
                a = row[j]
                pivots[j] = {i: x/a for i, x in row.items()}
                break
            a = row[j]
            for i, x in pivots[j].items():
                r = row.get(i, 0)-a*x
                if r:
                    row[i] = r
                else:
                    row.pop(i, None)
    return len(pivots)


def lie(b, c, tensors):
    dim = [5, b, c]
    cols = [0, 25, 25+b*b]
    unknowns = 25+b*b+c*c
    rows = {}
    for r, table in enumerate(tensors):
        for triple, val in table.items():
            for site, d in enumerate(dim):
                for h in range(d):
                    idx = list(triple)
                    idx[site] = h
                    row = rows.setdefault((r, *idx), {})
                    row[cols[site]+d*triple[site]+h] = val
    # All three infinitesimal/projective variables are on arguments of a trilinear form.
    kernel = [{i: v for i, v in row.items() if i >= 25} for row in rows.values()]
    nonzero = [r for r in kernel if r]
    total_dim = unknowns-rank(rows.values())
    kernel_dim = unknowns-25-rank(nonzero)
    assert total_dim-kernel_dim == 4
    print(f"5 x {b} x {c}, length {len(tensors)}: Lie dimension {total_dim}, "
          f"kernel {kernel_dim}, projection 4.")


def cycles():
    X = {(0, i, i): 1 for i in range(8)}
    for offset, step in [(0, 1), (4, -1)]:
        for i in colors:
            X[i+1, offset+i, offset+(i+step) % 4] = 1
    seen = []
    for w in permutations(colors):
        for r in range(8):
            u = r
            for i in w:
                targets = [v for j, x, v in X if j == i+1 and x == u]
                if not targets:
                    break
                u, = targets
            else:
                assert u == r
                seen.append(u)
    assert sorted(seen) == list(range(8))
    lie(8, 8, [X, {tr: tr[0]*v for tr, v in X.items() if tr[0]}])

    Y = X.copy()
    Y[0, 9, 8] = 1
    ts = (1, 3, 6, 13)
    for i, t in enumerate(ts):
        Y[i+1, 8, 9+i] = 1
        Y[i+1, 9, 9+i] = t
    for perm in permutations(ts):
        if perm == ts:
            continue
        assert any((perm[i]-perm[0])*(ts[1]-ts[0]) !=
                   (ts[i]-ts[0])*(perm[1]-perm[0]) for i in (2, 3))
    lie(10, 13, [Y])


def sixes():
    X = {(0, i, i): 1 for i in range(12)}
    ratio, det = set(), []
    for offset, q in [(0, (2, 3, 5, 7)), (6, (11, 13, 17, 19))]:
        det.append((q[0]+q[1])*(q[2]+q[3]))
        for i in colors:
            X[i+1, offset+i//2, offset+2+i] = 1
            X[i+1, offset+2+(i^1), offset+1-i//2] = q[i]
            ratio.add(Fraction(q[i^1], q[i]))
    assert len(ratio) == 8 and abs(det[0]) != abs(det[1])
    lie(12, 12, [X])


def grade():
    # Cyclic-algebra exponent from the lift of the generator of C2.
    # For the 4-cycle action the color involution shifts grades by two.
    shift = (1, 1, 0, 0)
    sigma = (2, 3, 0, 1)
    assert all(shift[i]+shift[sigma[i]] == 1 for i in colors)
    assert sum(shift) % 4 == 2
    tests = 0
    for h in product((-3, 1, 2), repeat=3):
        H = h + (1/Fraction(prod(h)),)
        for step in (1, -1):
            d = {0: 1}
            for i in range(3):
                s = step*i % 4
                d[(s+step) % 4] = H[s]*d[s]
            assert all(d[(i+step) % 4] == d[i]*H[i] for i in colors)
            tests += 4
    print(f"Half-turn has degree 2 mod 4 and integral boundary 1, {tests} diagonal identities.")


def readings():
    # sigma adds 2 mod 4.  In the first model the two oriented cycles
    # use the even and odd positions of a single regular orbit respectively.
    tests = 0
    for t, a, b, u, v in product((-3, 2, 5), repeat=5):
        z = (a, b, Fraction(t, a), Fraction(t, b))
        h = (u, v, 1, Fraction(t, u*v))
        for r, step in enumerate((1, -1)):
            W = [z[i] if i % 2 == r else 1 for i in colors]
            assert prod(W) == t
            d = {0: Fraction(1)}
            for i in range(3):
                s = i*step % 4
                d[(s+step) % 4] = d[s]*h[s]/W[s]
            for i in colors:
                assert d[(i+step) % 4]*W[i] == d[i]*h[i]
                tests += 1
            # Within one six-space the tau pairs are {0,1} and {2,3}.
            W = [z[r+2*(i//2)] for i in colors]
            s = [1, Fraction(h[0]*h[1])/W[0]]
            d = [Fraction(h[i]*s[i//2])/W[i] for i in colors]
            for i in colors:
                assert d[i]*W[i] == h[i]*s[i//2]
                assert s[1-i//2] == h[i]*d[i^1]
                tests += 2
    print(f"Relative norm readings: {tests} arrow equations in the two models.")


if __name__ == "__main__":
    cycles()
    sixes()
    grade()
    readings()
