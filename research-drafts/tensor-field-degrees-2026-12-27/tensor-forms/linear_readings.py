"""Linear readings in a single tensor orbit. Formulae of Tensor-Readings.tex.

This computes the possible readings and gives the simultaneous local counts.
It does not expand the number fields or the tensor in the existence proof.
"""
from argparse import ArgumentParser
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
import json

from tame_degrees import factors


def dot(a, b, modulus):
    if len(a) != len(b):
        raise ValueError("incompatible lengths")
    return sum(x*y for x, y in zip(a, b)) % modulus


def value(matrix, vector, modulus):
    return tuple(dot(row, vector, modulus) for row in matrix)


def kernel(matrix, rank, modulus):
    return {x for x in product(range(modulus), repeat=rank)
            if not any(value(matrix, x, modulus))}


def prime(n):
    return n >= 2 and factors(n) == ((n, 1),)


@lru_cache(maxsize=128)
def residue_table(prices):
    """Least elements and predecessor edges modulo the first generator."""
    m = prices[0]
    best = [None]*m
    pred = [None]*m
    best[0] = 0
    heap = [(0, 0)]
    while heap:
        n, i = heappop(heap)
        if n != best[i]:
            continue
        for index, step in enumerate(prices[1:], 1):
            j = (i+step)%m
            if best[j] is None or best[j] > n+step:
                best[j] = n+step
                pred[j] = (i, index)
                heappush(heap, (best[j], j))
    return best, pred


def counts(target, prices):
    if target < 0:
        return None
    best, pred = residue_table(prices)
    i = target % prices[0]
    if best[i] is None or best[i] > target:
        return None
    v = [(target-best[i])//prices[0]]+[0]*(len(prices)-1)
    while i:
        i, index = pred[i]
        v[index] += 1
    return v


class Readings:
    """One common family of tensor degrees and the corresponding vector sets."""
    def __init__(self, modulus, primes):
        self.g = g = modulus
        self.q = q = tuple(primes)
        self.r = len(q)-1
        if (g < 2 or self.r < 1 or len(set(q)) != len(q) or
                any(x < 3 or not prime(x) or g%x == 0 for x in q)):
            raise ValueError("choose distinct odd primes prime to g and at least two of them")
        self.parts = tuple(p**a for p, a in factors(g))
        conductor = (q[0]-1)*(q[1]-1)
        for b, x in product(self.parts, q):
            if x-2 < conductor.bit_length() and counts(b**(x-2), q[:2]) is None:
                raise ValueError("size condition (1) fails")
        self.threshold = max(b*((b-1)*sum(q[1:])+(q[0]-1)*(b*q[1]-1)) for b in self.parts)

    def mark(self, vector):
        if len(vector) != self.r:
            raise ValueError("wrong length")
        return self.g*(self.q[0]+sum(q*(a%self.g) for q, a in zip(self.q[1:], vector)))

    def witness(self, d, vector):
        """Certificate with counts at every primary place or None."""
        if len(vector) != self.r:
            raise ValueError("wrong length")
        if d <= 0 or d%self.g:
            return None
        result = {}
        for b in self.parts:
            s = self.g//b
            c = [0]+[(x*s)%b for x in vector]
            leftover = d//b-sum(a*q for a, q in zip(c, self.q))
            extra = counts(leftover, (self.q[0],)+tuple(b*q for q in self.q[1:]))
            if extra is None:
                return None
            c[0] = extra[0]
            for i in range(1, self.r+1):
                c[i] += b*extra[i]
            result[b] = c
        return result

    def recover(self, d, witnesses):
        """Check all counts and recover the vector using the Chinese remainder theorem."""
        vectors = [0]*self.r
        if d <= 0 or d%self.g or {int(b) for b in witnesses} != set(self.parts):
            raise ValueError("inconsistent degree or set of primary factors")
        for k, c in witnesses.items():
            b = int(k)
            if (len(c) != len(self.q) or any(type(x) is not int or x < 0 for x in c)
                    or b*sum(x*y for x, y in zip(c, self.q)) != d):
                raise ValueError("invalid counts")
            s = self.g//b
            inv = pow(s, -1, b)
            for i in range(self.r):
                vectors[i] += s*inv*(c[i+1]*inv % b)
        return tuple(v % self.g for v in vectors)

    def vectors(self):
        return product(range(self.g), repeat=self.r)

    def readings(self, d):
        return {v for v in self.vectors() if self.witness(d, v) is not None}

    def marked_singletons(self):
        return all(self.readings(self.mark(x)) == {x} for x in self.vectors())

    def outcomes(self, d, matrix):
        """Map each attainable value to one reading and a count certificate."""
        out = {}
        for v in self.vectors():
            proof = self.witness(d, v)
            if proof is not None:
                out.setdefault(value(matrix, v, self.g), (v, proof))
        return out

    def extend(self, vector, degree, before=None, after=None):
        """The scalar restriction rule. Missing ambiguity factors are one."""
        if len(vector) != self.r or degree < 1:
            raise ValueError("invalid length or degree")
        before, after = before or {}, after or {}
        scalar = 0
        for b in self.parts:
            old, new = before.get(b, 1), after.get(b, 1)
            if old <= 0 or new <= 0 or b % old or old % new or degree*new % old:
                raise ValueError("invalid local ambiguity indices")
            s = self.g//b
            scalar += s*pow(s, -1, b)*(degree*new//old)
        return tuple(x*scalar % self.g for x in vector)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--modulus", type=int, default=2)
    ap.add_argument("--primes", default="11,13,17")
    ap.add_argument("--degree", type=int)
    ap.add_argument("--matrix", help='JSON rows, for example "[[1,1]]"')
    args = ap.parse_args()
    lab = Readings(args.modulus, tuple(map(int, args.primes.split(","))))
    if args.degree is None:
        print("All readings for multiples of %d at least %d." % (lab.g, lab.threshold))
        print("All marks unique:", lab.marked_singletons())
        for x in lab.vectors():
            print(x, "->", lab.mark(x))
        return
    matrix = json.loads(args.matrix) if args.matrix else [
        [int(i == j) for j in range(lab.r)] for i in range(lab.r)]
    out = lab.outcomes(args.degree, matrix)
    print(json.dumps({"degree":args.degree, "locally_possible":bool(out),
                      "global_zero_possible":(0,)*len(matrix) in out,
                      "values":[{"value":v, "reading":x, "counts":c}
                                for v, (x, c) in out.items()]}, indent=2))


if __name__ == "__main__":
    main()
