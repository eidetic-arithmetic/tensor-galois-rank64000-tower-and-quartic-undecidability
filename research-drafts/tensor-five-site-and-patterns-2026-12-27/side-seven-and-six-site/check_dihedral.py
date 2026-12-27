"""The oriented dihedral norm and the pencil over the fourth root of 17."""
from itertools import product, permutations
from math import prod

p = 149
j = 44
roots = [7*pow(j, i, p) % p for i in range(4)]
assert j*j % p == p - 1
assert all(pow(x, 4, p) == 17 for x in roots)
assert len(set(roots)) == 4
assert 3 not in {x*x % 17 for x in range(17)}
assert 16 in {x**4 % 17 for x in range(17)}
assert any(t*t % 64 == 17 and t % 8 == 1 for t in range(64))


def table(t):
    a = {}
    for b in (0, 1):
        for h in (0, 1):
            a[4+b, 2*h+b, h] = 1
        for i in range(4):
            a[4+b, 4+i, 2+2*i+b] = 1
            a[i, 2*(i % 2)+b, 2+2*i+(1-b)] = (1+roots[i]+(-1)**b*j) % p
    for i in range(4):
        a[i, 4+(i ^ 2), 1-i % 2] = t*(1+2*roots[i]) % p
    assert len(a) == 24 and all(a.values())
    return a


def lie_rank(t):
    n = (6, 8, 10)
    offsets = (0, 36, 100)
    rows = {}
    for e, v in t.items():
        for k in range(3):
            for b in range(n[k]):
                f = e[:k]+(b,)+e[k+1:]
                i, h = (e[k], b) if k < 2 else (b, e[k])
                rows.setdefault(f, {})[offsets[k]+i*n[k]+h] = v if k < 2 else -v
    basis = {}
    for row in rows.values():
        d = {a: x % p for a, x in row.items() if x % p}
        while d:
            a = min(d)
            if a not in basis:
                inv = pow(d[a], -1, p)
                basis[a] = {b: x*inv % p for b, x in d.items()}
                break
            c = d[a]
            for b, x in basis[a].items():
                y = (d.get(b, 0)-c*x) % p
                if y:
                    d[b] = y
                else:
                    d.pop(b, None)
    return len(basis)


def monomial(t):
    ratios = []
    for i in range(4):
        r = []
        for b in (0, 1):
            u, w = 2*(i % 2)+b, 2+2*i+(1-b)
            denom = t[4+b, u, i % 2]*t[4+(1-b), 4+i, w]
            r.append(t[i, u, w]*pow(denom, -1, p) % p)
        ratios.append(r[0]*pow(r[1], -1, p) % p)
    inv = [pow(x, -1, p) for x in ratios]
    assert len(set(ratios+inv)) == 8
    print("Ratios", ratios, "and inverses", inv)
    # All permutations respecting the two degree partitions on A,C.
    # y-incidence determines the partition of B, and the two y rows
    # determine U,W once the signs and P,V permutations have been chosen.
    support = []
    for f, s in product((0, 1), repeat=2):
        for pi in permutations(range(4)):
            for pv in permutations(range(4)):
                maps = (list(pi)+[4+f, 5-f],
                        [2*(a ^ s)+(b ^ f) for a in (0, 1) for b in (0, 1)] +
                        [4+pv[i] for i in range(4)],
                        [s, 1-s]+[2+2*pv[i]+(b ^ f) for i in range(4) for b in (0, 1)])
                if not all((maps[0][a], maps[1][b], maps[2][c]) in t for a, b, c in t):
                    continue
                assert pi == pv
                support.append((f, s, pi))
    survivors = [(f, s, pi) for f, s, pi in support
                 if all((inv if f else ratios)[pi[i]] == ratios[i] for i in range(4))]
    assert survivors == [(0, 0, tuple(range(4)))]
    print(f"{len(support)} support permutations. Only the identity preserves the ratios.")


def comparison():
    count = 0
    target = table(1)
    for t, k0, k1, h0, h1, h2 in product((1, 3, 7), repeat=6):
        d = k0*k1 % p
        h = [h0, h1, h2, t*t*d*d*pow(h0*h1*h2, -1, p) % p]
        assert prod(h) % p == t*t*d*d % p
        k = [k0, k1]
        r = [1, h0*h2*pow(t*d, -1, p) % p]
        u = [r[a]*pow(k[b], -1, p) % p for a, b in product((0, 1), repeat=2)]
        v = [h[i]*r[i % 2]*pow(d, -1, p) % p for i in range(4)]
        w = [x*y % p for x in v for y in k]
        for (a, b, c), val in table(t).items():
            assert (val*(r+w)[c]-(h+k)[a]*(u+v)[b]*target[a, b, c]) % p == 0
            count += 1
    print(f"All {count} comparison equations pass in the split reduction.")


if __name__ == "__main__":
    print("Modulo 149 the roots are", roots, "and the imaginary unit is 44.")
    assert lie_rank(table(1)) == lie_rank(table(3)) == 194
    print("Lie rank 194 of 200 at both 1 and 3.")
    monomial(table(1))
    comparison()
