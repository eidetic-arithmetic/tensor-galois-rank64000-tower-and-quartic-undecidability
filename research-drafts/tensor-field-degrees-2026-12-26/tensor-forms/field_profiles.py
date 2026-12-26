"""Degree profiles of two individual fields, Tensor-Filters §§2–5.

Each (u,s) denotes the degree p**u*s for any prime p = 1 mod m.
A profile uses two character lists on separate translation coordinates.
No translation vector space or large degree integer has to be expanded.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import gcd, lcm, prod
from sympy import divisors, factorint, nextprime
from field_lattices import FieldCost, crt, project, reduce_branches, splitting_prime


def _factor(m):
    return {int(q):int(f) for q,f in factorint(m).items()}


def _val(a,q,f):
    if not a:
        return f
    v = 0
    while v<f and a%q==0:
        a //= q
        v += 1
    return v


def _multiset(values,m):
    if isinstance(values,dict):
        values = Counter(values)
    else:
        values = Counter(list(values))
    if any(type(a) is not int or type(t) is not int or t < 0 for a,t in values.items()):
        raise ValueError("integer labels and nonnegative multiplicities required")
    return project(values,m)


@dataclass
class Profile:
    m: int
    left: object
    right: object

    def __post_init__(self):
        if type(self.m) is not int or self.m<1:
            raise ValueError("positive integer modulus required")
        self.left = _multiset(self.left,self.m)
        self.right = _multiset(self.right,self.m)
        self.h = sum(self.left.values())
        if self.h!=sum(self.right.values()):
            raise ValueError("equal ranks required")
        self.faithful = all(gcd(a,self.m)==1 for a in self.left+self.right)

    def field_cost(self,p=None):
        if p is None:
            p = splitting_prime(self.m)
        return FieldCost(p,self.m,self.left,self.right,{})

    def t(self,d):
        if d<=0 or self.m%d:
            raise ValueError("projection modulus must divide m")
        return sum((project(self.left,d)-project(self.right,d)).values())

    def exponent(self,s):
        """First p-exponent given any positive cofactor s prime to p."""
        if type(s) is not int or s<=0:
            raise ValueError("positive cofactor required")
        if self.faithful:
            return self.h+self.t(self.m//gcd(self.m,s))
        return min((u for u,a in self.matchings() if s%a==0),default=None)

    def projections(self):
        """Character and kernel test by subgroup order; independent of matchings."""
        m = self.m
        def kernels(values,d):
            out = Counter()
            for i,t in values.items():
                out[gcd(i,d)] += t
            return out
        return reduce_branches((self.h+self.t(d),m//d) for d in divisors(m)
                               if self.faithful or kernels(self.left,d)==kernels(self.right,d))

    def matchings(self):
        """Factorial in rank, useful for small rank with many prime divisors."""
        m,h = self.m,self.h
        a,b = list(self.left.elements()),list(self.right.elements())
        exact = [[m//gcd(m,x-y) for y in b] for x in a]
        if self.faithful:
            return reduce_branches((2*h-j,lcm(*(exact[i][v] for i,v in zip(R,T))))
                    for j in range(h+1) for R in combinations(range(h),j)
                    for T in permutations(range(h),j))
        factors = _factor(m)
        def kernel_cost(x,y):
            value = 1
            for q,e in factors.items():
                u,v = _val(x,q,e),_val(y,q,e)
                if u!=v:
                    value *= q**(e-min(u,v))
            return value
        kernel = [[kernel_cost(x,y) for y in b] for x in a]
        def terms():
            for sigma in permutations(range(h)):
                k = lcm(*(kernel[i][sigma[i]] for i in range(h)))
                for j in range(h+1):
                    for R in combinations(range(h),j):
                        yield 2*h-j,lcm(k,*(exact[i][sigma[i]] for i in R))
        return reduce_branches(terms())


def sharp(h,faithful):
    """All h!*2**h terms, or all partial matchings in the faithful case."""
    if type(h) is not int or h<1:
        raise ValueError("positive integer rank required")
    q,primes = 2,[]
    for _ in range(h*h+h):
        q = int(nextprime(q))
        primes.append(q)
    eta = 2 if faithful else 0
    a,b = [],[]
    for row in range(h):
        a.append(crt(primes,[eta if i==row else 1 for i,j in product(range(h),repeat=2)]
                     +[2 if i==row else 1 for i in range(h)]))
        b.append(crt(primes,[eta if j==row else 1 for i,j in product(range(h),repeat=2)]
                     +[1]*h))
    return Profile(prod(primes),a,b)


def _minima(L):
    mins = []
    for a in sorted(L):
        if not any(a%b==0 for b in mins):
            mins.append(a)
    return mins


def bottom(ideals,weights=None):
    """Return the exact first-layer construction and its forbidden divisors."""
    ideals = list(ideals)
    if not ideals or any(type(t) is not int or t<1 for t in ideals):
        raise ValueError("nonempty positive integer list required")
    m = 2*lcm(*ideals)
    J = _minima(d for d in divisors(m) if not any((m//a)%d==0 for a in ideals))
    if weights is None:
        weights = {e:1 for e in J}
    if set(weights)!=set(J) or any(type(w) is not int or w<1 for w in weights.values()):
        raise ValueError("supply one positive integer coefficient per minimal obstruction")
    factors = _factor(m)
    moduli = [q**a for q,a in factors.items()]
    signed = Counter()
    for e in J:
        ev = _factor(e)
        for bits in product((0,1),repeat=len(ev)):
            pos = dict(zip(ev,bits))
            residues = [1+q**(ev[q]-1) if pos.get(q) else 1 for q in factors]
            signed[crt(moduli,residues)] += weights[e]*(-1)**sum(bits)
    if not J:
        return Profile(m,[1],[1]),J
    return Profile(m,+signed,-signed),J


def levels(m,f):
    """Prescribe the normalized table. Return (profile, substitution b, weight w).

    f is a dict keyed by all divisors of m, nonincreasing under divisibility.
    The explicit lists can grow exponentially in the number of tests.
    """
    if type(m) is not int or m<1 or set(f)!=set(divisors(m)):
        raise ValueError("supply all divisors of a positive modulus")
    if (f[m]!=0 or any(type(t) is not int or t<0 for t in f.values())
            or any(f[x]<f[y] for x,y in product(f,repeat=2) if y%x==0)):
        raise ValueError("table must decrease under divisibility to zero")
    if f[1]==0:
        return Profile(m,[1],[1]),1,1
    L = f[1]
    J = [_minima(e for e in f if f[m//e]>=j) for j in range(1,L+1)]
    factors = _factor(m)
    tests = [[_factor(e) for e in subset] for subset in J]
    sizes = [2**sum(len(E)-1 for E in T) for T in tests]
    w = max(sizes)
    # Assign disjoint first-block codes to levels, variable width per level.
    offsets = [{q:0 for q in factors}]
    for T in tests:
        offsets.append({q:offsets[-1][q]+2**sum(E.get(q)==1 for E in T)
                        for q in factors})
    b = 1
    for q,a in factors.items():
        while (q-1)*q**(b-1)<offsets[-1][q]:
            b += 1
        for i in range(2,a+1):
            room = max(2**sum(E.get(q)==i for E in T) for T in tests)
            while q**b<room:
                b += 1

    def address(j,choices):
        slots = {q:[0]*(a+1) for q,a in factors.items()}
        for E,bits in zip(tests[j],choices):
            for (q,v),bit in zip(E.items(),bits):
                slots[q][v] = 2*slots[q][v]+bit
        rs = []
        for q,z in slots.items():
            code = z[1]+offsets[j][q]
            first = 1+code+code//(q-1)
            rs.append(first+sum(x*q**(b*(i-1)) for i,x in enumerate(z) if i>=2))
        return crt([q**(a*b) for q,a in factors.items()],rs)

    sides = []
    for sign in (0,1):
        counts = Counter()
        for j,T in enumerate(tests):
            possibilities = [[bits for bits in product((0,1),repeat=len(E))
                              if sum(bits)%2==sign] for E in T]
            for choices in product(*possibilities):
                counts[address(j,choices)] += w//sizes[j]
        sides.append(counts)
    return Profile(m**b,*sides),b,w


def two_visible():
    """Sharp b=2, w=h=3 for the three-coordinate table in §5."""
    values = [[1,5,9],[1,2,4],[1,2,3]]
    return Profile(60**2,*[[crt([16,9,25],[row[(i+sign*j)%3]
                            for j,row in enumerate(values)]) for i in range(3)]
                          for sign in [0,1]])


if __name__ == "__main__":
    sample = Profile(24,[1,11],[17,7])
    print("m, p, h:",sample.m,sample.field_cost().p,sample.h)
    print("Minimal degrees as (u,s) = p^u s:",sample.matchings())
    print("Threshold on three coordinates:",two_visible().projections())
