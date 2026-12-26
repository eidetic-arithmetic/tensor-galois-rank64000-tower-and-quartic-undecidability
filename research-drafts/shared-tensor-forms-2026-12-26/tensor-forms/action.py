"""Exact examples for Tensor-Action, §§4,6,7. Requires SymPy 1.14."""
from dataclasses import dataclass
from itertools import product
from math import lcm
from sympy import Matrix, prime, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


@dataclass(frozen=True)
class Triangle:
    """Three pair sizes and a list of numerators for Brauer invariants."""
    degrees: tuple
    colors: tuple


@dataclass(frozen=True)
class Coset:
    """The three-site comparison R product A_i^n_i = S product B_i^n_i.

    At (p,q) from primes and modulus m in periods, a color c gives
    invariants c/m at p and -c/m at q. All three oriented edges carry
    the same class along the cycle 1 -> 2 -> 3 -> 1.
    """
    periods: tuple
    primes: tuple
    A: tuple
    B: tuple
    R: Triangle
    S: Triangle

    def multiply(self,x,y):
        return Triangle(tuple(a*b for a,b in zip(x.degrees,y.degrees)),
                        tuple((a+b)%m for a,b,m in zip(x.colors,y.colors,self.periods)))

    def power(self,x,n):
        if not isinstance(n,int) or n<0:
            raise ValueError("exponents must be nonnegative integers")
        return Triangle(tuple(a**n for a in x.degrees),
                        tuple(n*c%m for c,m in zip(x.colors,self.periods)))

    def evaluate(self,n):
        if len(n)!=len(self.A):
            raise ValueError("one exponent per variable")
        r,s = self.R,self.S
        for a,b,j in zip(self.A,self.B,n):
            r = self.multiply(r,self.power(a,j))
            s = self.multiply(s,self.power(b,j))
        return r,s

    def contains(self,n):
        r,s = self.evaluate(n)
        return r==s


def compile_coset(generators, offset):
    """Input has one lattice generator per COLUMN, offset is an integer vector."""
    g,h = Matrix(generators),Matrix(offset)
    r = len(h)
    if g.rows!=r or h.cols!=1 or not r or any(not x.is_Integer for x in list(g)+list(h)):
        raise ValueError("integer generators and an integral offset of matching height required")
    if not g.cols:
        d,u = g,Matrix.eye(r)
    else:
        d,u,_ = (x.to_Matrix() for x in smith_normal_decomp(
            DomainMatrix.from_Matrix(g).convert_to(ZZ)))
    rows = []
    congruences = []
    for i in range(r):
        m = abs(int(d[i,i])) if i<d.cols else 0
        if m>1:
            congruences.append((i,m))
        if m==0:
            rows.append((i,int(prime(len(rows)+1))))
    periods = tuple(m for i,m in congruences)
    pairs = tuple((int(prime(len(rows)+2*j+1)),int(prime(len(rows)+2*j+2)))
                  for j in range(len(periods)))
    D = lcm(*periods)
    def diagram(v,positive):
        first = D
        for i,p in rows:
            first *= p**max(0,int(v[i])*(1 if positive else -1))
        return Triangle((first,D,D),
                        tuple(int(v[i])%m if positive else 0 for i,m in congruences))
    a = tuple(diagram(u[:,j],True) for j in range(r))
    b = tuple(diagram(u[:,j],False) for j in range(r))
    return Coset(periods,pairs,a,b,diagram(u*h,False),diagram(u*h,True))


def parity_witnesses(branches, pad=True):
    """A root with fixed letters, with binary independent children at each.

    Child action 0 means split and 1 means a flip under one common involution.
    Each child is conditional on the chosen root. Product types use bitwise OR.
    The two output lists are root letters for the two witness tensors.
    """
    if branches<1:
        raise ValueError("at least one child required")
    labels = range(1<<branches)
    common = (0,) if pad else ()
    return tuple(tuple(v for v in labels if v.bit_count()%2==s)+common for s in [0,1])


def match_products(roots,branches,pad=True):
    """Match every root of the products, or report a simultaneous fixed point."""
    even,odd = parity_witnesses(branches,pad)
    idx = {v:i for i,v in enumerate(odd)}
    out = {}
    for t,w in enumerate(roots):
        if w==0:
            raise ValueError("there is a simultaneous fixed assignment")
        if not 0<w<1<<branches:
            raise ValueError("child action outside specified size")
        least = w & -w
        for j,v in enumerate(even):
            # On the optional common letter simply use the identity.
            k = j if pad and j==len(even)-1 else idx[v^least]
            assert (w|v)==(w|odd[k])
            out[t,j] = t,k
    assert len(set(out.values()))==len(out)
    return out


if __name__=='__main__':
    situation = compile_coset([[2,0],[2,3],[0,3]], [1,2,1])
    print(situation)
    for n in product(range(1,9),repeat=3):
        if situation.contains(n):
            print(n)
