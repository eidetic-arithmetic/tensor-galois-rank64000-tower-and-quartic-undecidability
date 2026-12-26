"""Degree sets in Tensor-Lattices and Tensor-Filters.

A pair (u,s) represents p**u * s, where p does not divide s. This leaves
very large field degrees in exact factored form. Character lists are maps
from exponents mod m to multiplicities, e.g. {1:2, 3:1} for m=4.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import gcd, prod
from sympy import divisors, isprime, nextprime


def reduce_branches(entries):
    # Return the antichain for divisibility. Do not evaluate p**u.
    out = []
    for u,s in sorted(set(entries)):
        if not any(v<=u and s%t==0 for v,t in out):
            out.append((u,s))
    return tuple(out)


def project(mult,d):
    y = Counter()
    for i,n in mult.items():
        y[i%d] += n
    return +y


def checked(mult,m):
    if any(not isinstance(a,int) or not isinstance(v,int) or v<0
           for a,v in mult.items()):
        raise ValueError("expected integer labels and nonnegative multiplicities")
    return project(mult,m)


def marks_exist(d,marks):
    """Test fixed counts at all subgroups of a cyclic group of order d."""
    summands = {}
    for e in reversed(divisors(d)):
        rem = marks[e]-sum(n for f,n in summands.items() if f%e==0)
        if rem<0 or rem%(d//e):
            return False
        # Store number of points on the orbits with stabilizer of order e.
        summands[e] = rem
    return True


@dataclass
class FieldCost:
    p: int
    m: int
    left: dict
    right: dict
    common: dict

    def __post_init__(self):
        if self.m<1 or not isprime(self.p) or (self.p-1)%self.m:
            raise ValueError("m must divide p-1 for a prime p")
        self.left,self.right,self.common = map(
            lambda table:checked(table,self.m),(self.left,self.right,self.common))
        if self.common-self.left or self.common-self.right:
            raise ValueError("impossible intersection")
        self.a,self.b,self.c = (sum(z.values()) for z in
                               (self.left,self.right,self.common))
        self.faithful = all(gcd(i,self.m)==1 for i in self.left+self.right)

    @classmethod
    def prefixes(cls,p,m,left,right):
        return cls(p,m,left,right,checked(left,m)&checked(right,m))

    def excess(self,d):
        if d<1 or self.m%d:
            raise ValueError("subgroup order must divide m")
        return sum((project(self.left,d)-project(self.right,d)).values())

    def least_exponent(self,s):
        """First u with p**u * s successful. None means no degree works."""
        if s<=0 or s%self.p==0:
            raise ValueError("positive p-free part required")
        if self.a>self.b:
            return None
        if self.faithful:
            return self.a-self.c+self.excess(self.m//gcd(self.m,s))
        return min((u for u,b in self.branches() if s%b==0),default=None)

    def branches(self, general=False):
        """All successful degrees are multiples of one of the returned pairs."""
        if self.a>self.b:
            return ()
        if not general and self.faithful:
            return reduce_branches((self.a-self.c+self.excess(d),self.m//d)
                                   for d in divisors(self.m))
        # Mark algorithm of Theorem 4.1, specialized to split cyclic modules.
        # Simultaneous negation of all character labels (duality) has no
        # effect on the fixed dimensions or on the common multiplicities.
        out = []
        for d in divisors(self.m):
            aa,bb,ii = (project(z,d) for z in (self.left,self.right,self.common))
            types = sorted(aa+bb)
            possible = [range(min(self.b-self.a,bb[i]-ii[i])+1) for i in types]
            for values in product(*possible):
                if sum(values)>self.b-self.a:
                    continue
                j = dict(zip(types,values))
                exps = {e:sum(bb[i]-aa[i]-j[i] for i in types if i%e==0)
                        for e in divisors(d)}
                if min(exps.values())<0:
                    continue
                if not marks_exist(d,{e:self.p**u for e,u in exps.items()}):
                    continue
                rank = sum(j[i]+min(aa[i],bb[i]-j[i]) for i in types)
                out.append((self.a+self.b-self.c-rank,self.m//d))
        return reduce_branches(out)


def gaussian(n,k,p):
    if not 0<=k<=n:
        return 0
    k = min(k,n-k)
    return prod(p**(n-i)-1 for i in range(k))//prod(p**(k-i)-1 for i in range(k))


def splitting_prime(m):
    """Smallest prime congruent to one modulo m, using exact small examples."""
    if m<1:
        raise ValueError("positive modulus required")
    n = m+1
    while not isprime(n):
        n += m
    return n


def crt(moduli,residues):
    """Chinese remaindering for pairwise coprime moduli."""
    M = prod(moduli)
    return sum(a*(M//q)*pow(M//q,-1,q) for a,q in zip(residues,moduli,strict=True))%M


class PriceComparison:
    """Five complete-edge colors. Site names are (color,index), both zero based."""
    def __init__(self,sizes):
        if len(sizes)!=5 or min(sizes)<1:
            raise ValueError("five positive color sizes required")
        self.sizes = tuple(sizes)
        primes = []
        for n in self.sizes:
            q = int(nextprime(n))
            while q in primes:
                q = int(nextprime(q))
            primes.append(q)
        self.q = tuple(primes)
        self.m = prod(primes)
        self.p = splitting_prime(self.m)

    def label(self,edge):
        assignment = dict(edge)
        if len(edge)!=5 or set(assignment)!=set(range(5)):
            raise ValueError("not a complete edge")
        digits = [assignment[i] for i in range(5)]
        if any(not 0<=j<n for j,n in zip(digits,self.sizes)):
            raise ValueError("site outside palette")
        return crt(self.q,[j+1 for j in digits])

    def encode(self,weights):
        if any(n<0 or int(n)!=n for n in weights.values()):
            raise ValueError("nonnegative integral inventory required")
        return {self.label(e):int(n) for e,n in weights.items() if n}

    def references(self,weights,t=1):
        """Lift integral margins at scale t using the first missing site."""
        if t<=0:
            raise ValueError("positive dilation required")
        refs = []
        for i in range(5):
            h = Counter()
            for edge,n in weights.items():
                lifted = frozenset((c,j if c!=i else 0) for c,j in edge)
                h[self.label(lifted)] += t*n
            if any(v!=int(v) or v<0 for v in h.values()):
                raise ValueError("required margin is not a nonnegative integer")
            refs.append({k:int(v) for k,v in h.items() if v})
        return refs

    def tests(self,x,refs):
        """Excess over the lower exponent R for all five reference fields."""
        a = self.encode(x)
        R = sum(a.values())
        if len(refs)!=5 or any(sum(b.values())!=R for b in refs):
            raise ValueError("inconsistent reference dimensions")
        return tuple(FieldCost(self.p,self.m,a,b,{}).least_exponent(q)-R
                     for q,b in zip(self.q,refs))

    def cost(self,x,y):
        return FieldCost.prefixes(self.p,self.m,self.encode(x),self.encode(y))
