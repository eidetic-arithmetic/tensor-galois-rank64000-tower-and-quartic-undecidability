"""Exact finite tests of the directed graph, including the order within the line pencil."""
from fractions import Fraction as Q
from itertools import permutations, product


def orbit(n):
    c, s, d, t = 1, 0, 1, 0
    for i in range(n):
        assert c % 2 and d % 2 and s % 4 == 0 and t % 4 == 0
        yield c*d, s*d, c*t, s*t
        c, s = 3*c-4*s, 4*c+3*s
        d, t = 5*d-12*t, 12*d+5*t


def bit(i, j):
    q, x, y, _ = i
    r, u, v, _ = j
    den = q*r
    num = x*u + y*r - q*v - den
    assert num % 2 and den % 2
    return num*den > 0


def check():
    states = list(orbit(256))
    xs = [Q(x, q) for q, x, y, _ in states]
    ys = [Q(y, q) for q, x, y, _ in states]
    assert len(set(xs)) == len(set(ys)) == len(xs)
    for i, j in product(range(80), repeat=2):
        assert bit(states[i], states[j]) == (ys[j] < xs[i]*xs[j]+ys[i]-1)
        assert xs[i]+xs[j] == xs[i+j]*(1-xs[i]*xs[j])
        if i+j:
            assert xs[i]+xs[j] != xs[i+j-1]*(1-xs[i]*xs[j])
    print("Bilinear comparison and tangent sums: 6400 rational pairs.")

    # Test inclusion of half-planes exactly on the entire plane by
    # a sample of abscissas representing all cells of the arrangement.
    count = 0
    for i, j, k in permutations(range(16), 3):
        lines = (i, j, k)
        roots = sorted({(ys[u]-ys[v])/(xs[v]-xs[u])
                        for u, v in permutations(lines, 2)})
        probes = roots + [roots[0]-1, roots[-1]+1]
        probes += [(a+b)/2 for a, b in zip(roots, roots[1:])]
        heights = [tuple(xs[u]*x+ys[u]-1 for u in lines) for x in probes]
        included = all(a <= max(b, c) for a, b, c in heights)
        covers = all(a >= min(b, c) for a, b, c in heights)
        assert (included or covers) == (min(xs[j], xs[k]) < xs[i] < max(xs[j], xs[k]))
        count += 1
    print(f"Betweenness: both half-plane inclusions checked on all cells for {count} triples.")

    # Recover mutual witnesses from the orbit itself.
    for i in range(1, 20):
        assert any(bit(states[i], s) and bit(s, states[i]) for s in states)
    assert not any(bit(states[0], s) and bit(s, states[0]) for s in states)
    print("Mutual neighbors: 19 nonzero samples and the zero exception.")


if __name__ == "__main__":
    check()
