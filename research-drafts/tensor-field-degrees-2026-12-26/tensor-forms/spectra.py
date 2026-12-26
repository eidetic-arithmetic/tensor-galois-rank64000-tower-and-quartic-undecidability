"""Exact arithmetic for Tensor-Spectra. Positive degrees throughout.

An Eventual set consists of the multiples of any listed base, with the
membership of specified individual degrees reversed. Spectrum validates
the three simultaneous spectra and compiles the proof into arithmetic
instructions. Construction of local field composita is a separate step.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from sympy import factorint, isprime


def positive(values):
    vals = tuple(values)
    if any(type(v) is not int or v < 1 for v in vals):
        raise ValueError("degrees must be positive integers")
    return vals


def minima(values):
    out = []
    for v in sorted(set(positive(values))):
        if not any(v % w == 0 for w in out):
            out.append(v)
    return tuple(out)


@dataclass(frozen=True)
class Eventual:
    """Canonical finite description of an eventual union of multiples."""
    bases: tuple = ()
    flip: frozenset = frozenset()

    def __post_init__(self):
        object.__setattr__(self, "bases", minima(self.bases))
        object.__setattr__(self, "flip", frozenset(positive(self.flip)))

    def eventual(self, n):
        return n > 0 and any(n % a == 0 for a in self.bases)

    def __contains__(self, n):
        return self.eventual(n) != (n in self.flip)

    def __le__(self, other):
        # Try a multiple by a fresh prime to prove necessity off the exceptions.
        return (all(other.eventual(a) for a in self.bases) and
                all(n not in self or n in other for n in self.flip | other.flip))

    def _combine(self, other, bases, op):
        standard = Eventual(tuple(bases))
        diff = frozenset(n for n in self.flip | other.flip
                         if op(n in self, n in other) != (n in standard))
        return Eventual(standard.bases, diff)

    def __or__(self, other):
        return self._combine(other, self.bases + other.bases, lambda x,y:x or y)

    def __and__(self, other):
        return self._combine(other, (lcm(a,b) for a in self.bases
                                     for b in other.bases), lambda x,y:x and y)

    def density(self):
        terms = Counter()
        for a in self.bases:
            old = list(terms.items())
            terms[a] += 1
            for b, coeff in old:
                terms[lcm(a,b)] -= coeff
        return sum((Fraction(k, d) for d,k in terms.items()), Fraction(0))

    def upward(self):
        # A divisor chain from a successful degree to a hole must have
        # an adjacent success/failure transition at deletion of one prime.
        return all(self.eventual(n) and all(n//p not in self for p in factorint(n))
                   for n in self.flip)

    def additive(self):
        """Is the positive set closed under addition?"""
        if not self.bases:
            return not self.flip
        g = reduce(gcd, self.bases + tuple(self.flip))
        if self.bases != (g,):
            return False
        return all(not any(i in self and n-i in self for i in range(g,n//2+1,g))
                   for n in self.flip)

    def first(self):
        candidates = [n for n in self.flip if n in self]
        for a in self.bases:
            d = a
            while d not in self:
                d += a
            candidates.append(d)
        return min(candidates, default=None)

    def trace_generators(self):
        """Minimal additive generators of the field set's additive hull."""
        if not self.upward():
            raise ValueError("requires closure under multiples")
        if not self.bases:
            return ()
        # For base a and L the largest hole, all multiples in (L,L+a*(1+L//a)]
        # give a subtraction window. Beyond it subtract the first multiple > L.
        L = max(self.flip, default=0)
        top = max(L+a*(1+L//a) for a in self.bases)
        attainable = {0}
        result = []
        for n in range(1,top+1):
            if n not in attainable and n in self:
                result.append(n)
                for i in range(n,top+1):
                    if i-n in attainable:
                        attainable.add(i)
        return tuple(result)


@dataclass(frozen=True)
class Tail:
    """One delayed-progression construction of Lemma 4.3."""
    c: int
    g: int
    N: int

    @property
    def p(self):
        return int(min(factorint(self.g)))

    def cutoff(self, b):
        """b is [B:k_v] or an upper bound. All target multiples above work."""
        positive([b])
        k, q = 0, b
        while q >= self.p:
            k, q = k+1, q//self.p
        return max(self.N, self.c * b * k)


@dataclass(frozen=True)
class Spectrum:
    D: Eventual
    P: Eventual
    S: Eventual

    def __post_init__(self):
        if not self.D.upward():
            raise ValueError("field success must persist under taking multiples")
        if not self.S <= self.P <= self.D:
            raise ValueError("required S subset P subset D")
        if self.S.bases != self.P.bases:
            raise ValueError("primitive and symmetric tails must agree")
        if 1 in self.D:
            if self.S != Eventual((1,)):
                raise ValueError("degree one forces all symmetric degrees")
            return
        if self.D.bases == (1,):
            raise ValueError("a missing degree one rules out a cofinite field set")
        if 2 in self.D and 2 not in self.S:
            raise ValueError("every quadratic field has full symmetric group")
        for a in self.D.bases:
            if isprime(a):
                if a in self.D and a not in self.P:
                    raise ValueError("every prime-degree field is primitive")
                if a not in self.D and not self.S.eventual(a):
                    raise ValueError("deleted prime forces a symmetric tail")

    @classmethod
    def single(cls, bases, holes=()):
        d = Eventual(tuple(bases), frozenset(holes))
        return cls(d,d,d)

    def tails(self):
        if self.D.bases in ((), (1,)):
            return ()
        N = 1 + max((*self.D.bases,*self.P.bases,*self.D.flip,*self.P.flip,
                     *self.S.flip), default=0)
        tails = [Tail(1, b, N) for b in self.P.bases]
        for a in self.D.bases:
            if not self.P.eventual(a) and not isprime(a):
                c = int(min(factorint(a)))
                tails.append(Tail(c, a//c, N))
        return tuple(tails)

    def fixed(self, local_upper_bounds):
        """Iterate fixed-field tests after providing bounds for all tails.

        'symmetric', 'alternating' and 'tower' prescribe the normal closure
        type (a tower only requires a proper intermediate field). Handle the
        empty and universal cases directly as in the proof.
        """
        if self.D.bases in ((), (1,)):
            return
        L = max((*self.D.bases,*self.P.bases,*self.D.flip,*self.P.flip,
                 *self.S.flip), default=1)
        for t in self.tails():
            L = max(L, t.cutoff(local_upper_bounds[t.p]))
        for d in range(2,L+1):
            if d in self.D:
                yield d, ("symmetric" if d in self.S else
                          "alternating" if d in self.P else "tower")


if __name__ == "__main__":
    example = Spectrum(Eventual((4,), (4,)), Eventual((), (12,)), Eventual())
    print("Field, primitive, symmetric:", example)
    print("Tail instructions:", example.tails())
    print("Trace multiplier generators:", example.D.trace_generators())
