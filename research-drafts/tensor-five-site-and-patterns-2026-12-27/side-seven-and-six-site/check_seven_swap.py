"""The seven-cube sign pair. All rank certificates are over F_59."""
from itertools import product, permutations
from math import prod

prime = 59
x, y = 8, 10
assert (x*x-5) % prime == (y*y-41) % prime == 0


def tensor(c):
    # Sites are cyclically ordered. 0,...,3 are the quartic embeddings,
    # 4,5 the pair in the same order of first signs, and 6 the fixed line.
    t = {(6, 6, 6): c}
    for site in range(3):
        for a in (0, 1):
            e = (6, 4+a, 5-a)
            t[e[-site:]+e[:-site]] = 1
            for b in (0, 1):
                i = 2*a+b
                e = (5-a, i, i ^ 1)
                t[e[-site:]+e[:-site]] = (1+(-1)**a*x+(-1)**b*y if site == 0 else 1)
    assert len(t) == 19 and all(v % prime for v in t.values())
    return t


def rank(rows):
    basis = {}
    for d in rows:
        r = {k: v % prime for k, v in d.items() if v % prime}
        while r:
            j = min(r)
            if j not in basis:
                a = pow(r[j], -1, prime)
                basis[j] = {k: a*v % prime for k, v in r.items()}
                break
            a = r[j]
            for k, v in basis[j].items():
                c = (r.get(k, 0)-a*v) % prime
                if c:
                    r[k] = c
                else:
                    r.pop(k, None)
    return len(basis)


def lie(t):
    rows = {}
    for e, v in t.items():
        for j in range(3):
            for b in range(7):
                f = e[:j]+(b,)+e[j+1:]
                rows.setdefault(f, {})[49*j+7*e[j]+b] = v
    return rank(rows.values())


def sliced(t, axis):
    a = [[0]*7 for _ in range(7)]
    for e, v in t.items():
        if e[axis] < 6:
            i, j = e[:axis]+e[axis+1:]
            a[i][j] += v
    return sum((-1)**sum(u > v for i, u in enumerate(p) for v in p[i+1:]) *
               prod(a[i][p[i]] for i in range(7)) for p in permutations(range(7))) % prime


def main():
    t, u = tensor(1), tensor(-1)
    assert lie(t) == lie(u) == 142
    print("Modulo 59 at roots 8, 10, both Lie matrices have rank 142 of 147.")
    ratios = []
    for a, b in product((1, -1), repeat=2):
        ratios.append((1+a*x+b*y)*pow(1+a*x-b*y, -1, prime) % prime)
    assert len(set(ratios)) == 4
    print("Cyclic ratios:", ratios)
    d = [sliced(t, j) for j in range(3)]
    assert d == [sliced(u, j) for j in range(3)] and all(d)
    print("Common slice determinants:", d)
    count = 0
    for a in product((1, 2, 3, 7), repeat=3):
        h = list(a)+[-pow(prod(a), -1, prime)]
        d = h + [h[0]*h[1], h[2]*h[3], 1]
        for e in t:
            m = -prod(d[i] for i in e)
            assert (m*t[e] - u[e]) % prime == (m*u[e] - t[e]) % prime == 0
            count += 2
    print(f"{count} equations checked in the two directions.")


if __name__ == "__main__":
    main()
