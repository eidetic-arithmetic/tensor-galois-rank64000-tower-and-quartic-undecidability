"""Build the integer tensors in Tensor-Gaps and compare any intermediate fields.

Use 'python3 -B field_gaps.py 10 --write example.json' for actual arrays of side
3117. Output uses zero-based indices [left, right, product, coefficient].
For a compact calculation omit --write. Python 3.11+, standard library only.
"""
import argparse
from collections import Counter
from functools import lru_cache
import json
from math import isqrt, prod
from pathlib import Path

from exact_stabilizer import cube, table


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def initial(s):
    if s < 1:
        raise ValueError("need one or more primes")
    out, p = [], 2
    while len(out) < s:
        if prime(p):
            out.append(p)
        p += 1
    return out


def length(n):
    return n.bit_count() + n.bit_length() - 2


def profile(primes, split=()):
    primes = tuple(primes)
    split = set(split)
    if (not primes or len(primes) != len(set(primes)) or
            not split <= set(primes) or not all(prime(r) for r in primes)):
        raise ValueError("use distinct primes and a subset of them")
    N = 17 + 4*sum(r*length(r) + length(r+1) for r in primes)
    K = 3*N*N-2
    R = prod(r for r in primes if r not in split)
    d = R+(R+min(primes)-1)//min(primes)
    return dict(side=N, primes=primes, split=sorted(split), remaining=R,
                approximation=3*(1+max(primes))*R,
                whole_orbit_lower=(R+K-1)//K, section_slope=d,
                whole_orbit_upper=d)


def chain(n):
    a = 1
    for bit in bin(n)[3:]:
        yield a, a
        a *= 2
        if bit == "1":
            yield a, 1
            a += 1
    assert a == n


class System:
    """Binary chains. Each nontrivial block has one vector per cyclic position."""
    def __init__(self, primes):
        self.profile = profile(primes)
        self.primes = tuple(self.profile["primes"])
        self.blocks = []
        self.add = []
        self.marked = []
        self.width = {}

        def block(r, mark=False):
            i = sum(self.width.values())
            self.blocks.append(i)
            self.width[i] = r
            if mark:
                self.marked.append(i)
            return i

        self.h = block(1)
        self.a = block(1)
        self.q = block(1, True)
        for p in self.primes:
            slots = {1: self.q}
            for a, b in chain(p+1):
                slots[a+b] = block(1)
                self.add.append((slots[a], slots[b], 0, slots[a+b]))
            final = slots[p+1]
            slots = {1: block(p, True)}
            for a, b in chain(p):
                slots[a+b] = final if a+b == p else block(p)
                self.add.append((slots[a], slots[b], a, slots[a+b]))
        self.n = sum(self.width.values())
        assert 4*self.n+5 == self.profile["side"]

    def relations(self):
        """Every labelled relation after splitting. Order of summands is immaterial."""
        for i, j, shift, k in self.add:
            r, w = self.width[i], self.width[k]
            for x in range(r):
                yield i+x, j+(x+shift) % r, k+x % w

    def marked_indices(self):
        return [b+x for b in self.marked for x in range(self.width[b])]

    def extend(self, q, letters):
        w = [None]*self.n
        w[:3] = [0, 0, q]
        for b in self.marked[1:]:
            p = self.width[b]
            if len(letters[p]) != p:
                raise ValueError("wrong number of letters")
            w[b:b+p] = letters[p]
        for i, j, k in self.relations():
            v = w[i]+w[j]
            if w[k] not in (None, v):
                raise ValueError("inconsistent total")
            w[k] = v
        assert None not in w
        return w

    def optimal(self, split=()):
        q = profile(self.primes, split)["remaining"]
        letters = {p: [q+q//p+int(i < q % p) for i in range(p)] for p in self.primes}
        return self.extend(q, letters)

    def derivative(self, w):
        """Additional tangent direction, integral and valid in every characteristic."""
        q = w[self.q]
        letters = {}
        for b in self.marked[1:]:
            p = self.width[b]
            t = next(i for i in range(p) if w[b+i] >= q)
            letters[p] = [(p+1)*int(i == t) for i in range(p)]
        return self.extend(1, letters)

    def rotation(self, split=()):
        split = set(split)
        return [b+(x+int(r not in split)) % r for b in self.blocks
                for r in [self.width[b]] for x in range(r)]

class Periods:
    """Coordinates 0 for 1, 1..p-1 for the first p-1 periods mod p^2.

    Negative period index -1 denotes the constant, other indices are modulo p.
    """
    def __init__(self, p):
        self.p = p
        D = {pow(a, p, p*p) for a in range(1, p)}
        self.cosets = [sorted(a*((1+p*x) % (p*p)) % (p*p) for a in D)
                       for x in range(p)]
        self.index = {a: j for j, row in enumerate(self.cosets) for a in row}
        assert len(self.index) == p*(p-1)

    @lru_cache(None)
    def times(self, a, b):
        p = self.p
        out = Counter()

        def period(x, scale=1):
            x %= p
            if x == p-1:
                for j in range(1, p):
                    out[j] -= scale
            else:
                out[x+1] += scale

        if a < 0 and b < 0:
            out[0] = 1
        elif min(a, b) < 0:
            period(max(a, b))
        else:
            for v in self.cosets[(b-a) % p]:
                y = (1+v) % (p*p)
                if y == 0:
                    out[0] += p-1
                elif y % p == 0:
                    out[0] -= 1
                else:
                    period(a+self.index[y])
        return tuple((j,c) for j,c in out.items() if c)


def law(S, active=True):
    """Descend the equivariant law to an integer table using periods."""
    periods = {p: Periods(p) for p in S.primes}
    h, a = S.h, S.a
    terms = [(h,h,h,1), (a,a,a,1)]
    for i in S.blocks[1:]:
        p = S.width[i]
        for x in range(p):
            terms.append((h, i+x, i+x, i+1))
            if p > 1:
                for j, c in periods[p].times(0, x-1):
                    terms.append((h, i+x, i+j, c))
        if active and i in S.marked:
            terms.extend([(a,i,a,p), (i,a,a,p)])

    for i, j, shift, k in S.add:
        p, out = S.width[i], S.width[k]
        if p == 1:
            terms.append((i,j,k,1))
            if i != j:
                terms.append((j,i,k,1))
            continue
        for x in range(p):
            for y in range(p):
                v = (y-1+shift) % p if y else -1
                for z, c in periods[p].times(x-1, v):
                    if out == 1:
                        if z != 0:
                            continue
                        c *= p
                    terms.append((i+x,j+y,k+z,c))
                    # In the two-letter sum, translating already reverses the pair.
                    if not (out == 1 and i == j and 2*shift % p == 0):
                        terms.append((j+y,i+x,k+z,c))
    names = ["h", "a", "q"] + [f"b{i}" for i in range(3, S.n)]
    return table(names, terms)


def encoded_weights(w):
    """Exponents of H_g when g has entries t^(-w_i)."""
    z = [-x for x in w]
    return [0]+z+w+[0,0]+w+z+[0,0]


def arrays(primes):
    S = System(primes)
    src = cube(law(S))
    dst = cube(law(S, False))
    w = S.optimal()
    m, z = max(w), encoded_weights(w)
    assert len(z) == S.profile["side"]
    return {"rational": S.profile, "after_splitting": profile(primes, primes),
            "basis": src["basis"], "source": src["entries"],
            "target": dst["entries"],
            "inputs_diagonal_exponents": [m-e for e in z],
            "output_diagonal_exponents": [m+e for e in z]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s", type=int, help="number of consecutive primes from 2")
    parser.add_argument("--split", nargs="*", type=int, default=[])
    parser.add_argument("--write", type=Path,
                        help="write rational pair and rational witness to JSON")
    opt = parser.parse_args()
    ps = initial(opt.s)
    print(json.dumps(profile(ps, opt.split), indent=2))
    if opt.write:
        opt.write.write_text(json.dumps(arrays(ps), separators=(",",":"))+"\n")
