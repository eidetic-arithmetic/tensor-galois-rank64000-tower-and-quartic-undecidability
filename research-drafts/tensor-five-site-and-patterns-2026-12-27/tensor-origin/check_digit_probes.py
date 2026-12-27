"""Finite checks for the cut, elimination of states, and loop perturbations."""

from itertools import product
from math import gcd


def kill():
    live = dead = max_depth = 0
    for n in (1, 2, 3):
        for edges in product(range(n+1), repeat=2*n):
            closed = set(range(n))
            while True:
                new = {i for i in closed
                       if edges[2*i] in closed and edges[2*i+1] in closed}
                if new == closed:
                    break
                closed = new
            start = frozenset(range(n))
            states = {start}
            for j in range(1, n*n+1):
                states = {frozenset(edges[2*i+d] for i in s if edges[2*i+d] != n)
                          for d in (0, 1) for s in states}
                if frozenset() in states:
                    assert not closed
                    max_depth = max(max_depth, j)
                    dead += 1
                    break
            else:
                assert closed
                live += 1
    print(f"Binary partial automata with 1-3 states: {live} contain a closed "
          f"subsystem, {dead} admit a killing word, maximum shortest length {max_depth}.")


def decimate():
    n = 0
    for a, p, h, k, length in [(5, 2, 2, 12, 4), (4, 3, 1, 7, 4), (6, 5, 1, 6, 4)]:
        assert a**length <= p**(k-h) and (a-1) % p**h == 0
        for u in range(1, p**h):
            if u % p == 0:
                continue
            for b in range(a**length):
                r = u+p**h*((-u-p**k*b)*pow(p**h, -1, a**length) % a**length)
                assert r < p**k and (r+p**k*b) % a**length == 0
                for j in range(length+1):
                    v = (r+p**k*(b % a**j))//a**j
                    assert 0 < v < p**k and v % p**h == u
                    assert a**j*v == r+p**k*(b % a**j)
                    n += 1
    print(f"One cut: {n} intermediate residue identities in three prime bases.")


def pump():
    cases = residues = 0
    for a, p in [(2, 3), (3, 2), (5, 2), (2, 5)]:
        for d, length in product((1, 2, 3), range(3)):
            for U, V in [(0, 1), (1, 0), (2, a**d-1)]:
                M = p**7
                low = (U*a**d+V)*a**length+1
                orbit = set()
                word = U*a**d+V
                while (word*a**length+1) % M not in orbit:
                    j = len(orbit)
                    y = (word*a**length+1) % M
                    assert ((y-low)*(a**d-1) - a**length *
                            ((U*a**d+V)*(a**d-1)+V)*(pow(a, d*j, M)-1)) % M == 0
                    orbit.add(y)
                    word = (word*a**d+V) % M
                H = 1
                while not all(t in orbit for t in range(low % H, M, H)):
                    H *= p
                assert gcd(a, H) == 1 and H < M
                cases += 1
                residues += M//H
    print(f"Loop perturbations: {cases} finite orbits, "
          f"{residues} residues in the initial cylinders.")


if __name__ == "__main__":
    kill()
    decimate()
    pump()
