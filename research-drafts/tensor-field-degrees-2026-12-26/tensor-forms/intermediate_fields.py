"""Counting the field witnesses in Tensor-Bounds §3.

The arithmetic inputs are subspaces written as finite sets of vectors over
a finite field. The fast counting step uses literal addition on supplied
subspaces. For nonprime fields pass the appropriate vector addition.
"""
from collections import Counter
from fractions import Fraction
from field_lattices import gaussian
from quintic_fields import companion, encode, G
from sympy import eye, kronecker_product as kron


def avoiding(q,n,kernels,spaces,add=None):
    """Return the number of allowed r-spaces for r=0,...,n.

    'spaces' maps vector sets to dimensions. Only the subspaces contained
    in an individual kernel have to be supplied. 'add' defaults to addition
    modulo q for a prime field.
    """
    if add is None:
        def add(x,y):
            return tuple((a+b)%q for a,b in zip(x,y,strict=True))
    zero = frozenset([(0,)*n])
    coefficients = {zero:1}
    for K in kernels:
        if K not in spaces:
            raise ValueError("missing the kernel itself")
        updated = Counter()
        for B,i in spaces.items():
            if B<=K:
                mu = (-1)**i*q**(i*(i-1)//2)
                for M,a in coefficients.items():
                    if a:
                        span = frozenset(add(x,y) for x in M for y in B)
                        updated[span] += a*mu
        coefficients = updated
    result = [0]*(n+1)
    for M,a in coefficients.items():
        if not a:
            continue
        b = next(t for t in range(n+1) if q**t==len(M))
        for r in range(b,n+1):
            result[r] += a*gaussian(n-b,r-b,q)
    return tuple(result)


def polynomial(factors):
    """factors consists of (simple dimension, trivial flag, avoiding counts)."""
    terms = Counter({(0,0):1})
    for d,trivial,values in factors:
        updated = Counter()
        for r,multiplicity in enumerate(values):
            if multiplicity:
                for (a,b),c in terms.items():
                    updated[a+r*d,b+r*int(trivial)] += multiplicity*c
        terms = updated
    return terms


def count_fields(p,v,d,conjugacy_data):
    """Sum (3.1) and (3.2) over admissible complement conjugacy classes.

    Each input is (index of D, number of conjugates of D, dim V^D,
    polynomial P_D, list of P_<D,c> for EVERY c in the normalizer).
    Counts are for intermediate fields, and unrestricted at minimal degrees.
    """
    if p<2 or d<1:
        raise ValueError("a prime and a positive degree are required")
    u,a = 0,d
    while a%p==0:
        u,a = u+1,a//p
    t = v-u
    if t<0:
        return 0,0
    embedded,classes = 0,Fraction(0)
    for index,number,fixed,P,normal in conjugacy_data:
        if index!=a:
            continue
        for (r,b),mult in P.items():
            if r==t and mult:
                assert u+b>=fixed
                embedded+=number*mult*p**(u+b-fixed)
        classes+=Fraction(sum(c for Q in normal for (r,b),c in Q.items() if r==t),
                          len(normal))
    if classes.denominator!=1:
        raise ArithmeticError("inconsistent normalizer data")
    return embedded,int(classes)


def second_quintic_map():
    """The other degree-ten isomorphism class. See Tensor-Bounds §3."""
    z = companion([4,0,0,0,0,-14,0,0,0,0,1])
    y = companion(G)
    b = (16*eye(10)-z**5)/6
    inv = (y**4-3*y**2+eye(5)).inv()
    r = kron(b,inv)+kron(eye(10),(y**3-2*y)*inv)
    return encode(z,kron(z,eye(5))*r**2)


if __name__=="__main__":
    from pathlib import Path
    import json
    witness = second_quintic_map()
    Path("quintic-other.json").write_text(json.dumps(witness,separators=(',',':'))+'\n')
    print(witness["polynomial"])
