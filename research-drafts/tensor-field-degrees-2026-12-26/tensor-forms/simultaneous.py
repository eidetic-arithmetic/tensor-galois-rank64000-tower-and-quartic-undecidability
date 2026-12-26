"""Simultaneous degree sets, Tensor-Bounds §2.

Given separate translation coordinates, or p at least the number of
fields, the cyclic formula needs just the character lists after the
common intersection is removed and the dimension n of the joint sum.
A pair (u,v) represents the positive multiples of p**u * v.
"""
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, lcm, prod
from sympy import divisors, nextprime
from field_lattices import crt, reduce_branches
from field_profiles import _factor, _val


@dataclass
class MultiProfile:
    m: int
    rows: list
    n: int = None

    def __post_init__(self):
        if type(self.m) is not int or self.m<1 or len(self.rows)<2:
            raise ValueError("positive modulus and at least two lists required")
        self.h,self.s = len(self.rows[0]),len(self.rows)
        if any(len(a)!=self.h or any(type(x) is not int for x in a) for a in self.rows):
            raise ValueError("equal lengths and integer characters required")
        if self.n is None:
            self.n = self.h*self.s
        if type(self.n) is not int or not self.h<=self.n<=self.s*self.h:
            raise ValueError("invalid joint translation dimension")
        self.faithful = all(gcd(a,self.m)==1 for row in self.rows for a in row)

    def by_subgroups(self):
        out = []
        for d in divisors(self.m):
            kernels = [Counter(gcd(x,d) for x in a) for a in self.rows]
            if not all(c==kernels[0] for c in kernels):
                continue
            common = reduce(Counter.__and__,(Counter(x%d for x in a) for a in self.rows))
            out.append((self.n-sum(common.values()),self.m//d))
        return reduce_branches(out)

    def by_matching(self):
        """Exact and kernel constraints, with no enumeration of divisors."""
        h,s,m = self.h,self.s,self.m
        labels = range(h)
        factors = _factor(m)
        eq,ker = {},{}
        for edge in product(labels,repeat=s):
            row = [a[i] for i,a in zip(edge,self.rows)]
            eq[edge] = lcm(*(m//gcd(m,x-row[0]) for x in row[1:]))
            value = 1
            if not self.faithful:
                for q,f in factors.items():
                    orders = [_val(x,q,f) for x in row]
                    if max(orders)!=min(orders):
                        value *= q**(f-min(orders))
            ker[edge] = value

        def terms():
            if self.faithful:
                for j in range(h+1):
                    for first in combinations(labels,j):
                        for remaining in product(permutations(labels,j),repeat=s-1):
                            yield self.n-j,lcm(*(eq[e] for e in zip(first,*remaining)))
            else:
                for perms in product(permutations(labels),repeat=s-1):
                    edges = list(zip(labels,*perms))
                    minimum = lcm(*(ker[e] for e in edges))
                    for j in range(h+1):
                        for sub in combinations(edges,j):
                            yield self.n-j,lcm(minimum,*(eq[e] for e in sub))
        return reduce_branches(terms())


def maximal(s,h,faithful):
    if h<1 or s<2:
        raise ValueError("positive rank and at least two lists required")
    primes, q = [], 2
    for _ in range(h**s+h):
        q = int(nextprime(q))
        primes.append(q)
    labels, marker = range(h), 2 if faithful else 0
    rows = [[crt(primes,[marker if e[i]==u else 1 for e in product(labels,repeat=s)]
                     +[2 if i==0 and v==u else 1 for v in labels])
             for u in labels] for i in range(s)]
    return MultiProfile(prod(primes),rows)


def literal_constraints(group, dimensions, fixed, simultaneous):
    """Evaluate (2.1) on a group given by a full finite subgroup table.

    group is a dict mapping frozensets of elements to generating lists.
    dimensions=(n,h); fixed(H) returns the list of fixed dimensions for H.
    simultaneous(H) must return b_H, including small-field effects.
    """
    n,h = dimensions
    good = {D:len(set(fixed(D)))==1 for D in group}
    N = max(map(len,group))
    out = []
    for D in group:
        if all(val for H,val in good.items() if H<=D):
            b = simultaneous(D)
            if not 0<=b<=h:
                raise ValueError("invalid simultaneous rank")
            out.append((n-b,N//len(D)))
    return reduce_branches(out)
