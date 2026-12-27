"""Nine nonzero entries and the divided-power matrices of Tensor-Symmetry.

A monomial is a length-32 tuple of exponents, four per binary matrix
in row-major order, output coordinate first. Contracting such a monomial
with eight independent permutation-equivariant maps means looking up the
corresponding orbit counts on each map and multiplying.
"""
from collections import Counter
from itertools import permutations, product
from math import prod

words = ["00000000","10101111","10011111",
         "01101111","01000001","10000001",
         "00101110","00010010","10001101"]
source = [tuple(map(int,w)) for w in words]
target = [x for i,x in enumerate(source) if i not in (1,5)]


def monomial(inputs,outputs):
    h = [0]*32
    for x,y in zip(inputs,outputs,strict=True):
        for i in range(8):
            h[4*i+2*y[i]+x[i]] += 1
    return tuple(h)


def pair(T,i,j):
    v = [0]*4
    v[i] = v[2+j] = 1
    out = Counter()
    for w in product(range(2), repeat=4):
        sign = (-1)**sum(w)
        Y = [(0,0,0,0)+w, tuple(v)+tuple(1-x for x in w)]
        for X in product(T,repeat=2):
            out[monomial(X,Y)] += sign
    return {a:b for a,b in out.items() if b}


def determinant(T):
    rows = [(0,0),(1,0),(0,1)]
    cols = [T0[2:] for T0 in (source[i] for i in (0,2,3))]
    out = Counter()
    for p in permutations(range(3)):
        sign = (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        Y = [rows[i]+cols[p[i]] for i in range(3)]
        for X in product(T,repeat=3):
            out[monomial(X,Y)] += sign
    return {a:b for a,b in out.items() if b}

def times(A,B):
    out = Counter()
    for x,c in A.items():
        for y,d in B.items():
            out[tuple(a+b for a,b in zip(x,y,strict=True))] += c*d
    return {a:b for a,b in out.items() if b}


def factor(i,j):
    """Independent construction of the three factors in the paired identity."""
    det = {(1,0,0,1):1,(0,1,1,0):-1}
    sq = {(2,0,0,0):1}
    lists = [det if s in (i,j+2) or s>=4 else sq for s in range(8)]
    out = {}
    for keys in product(*lists):
        out[sum(keys,())] = prod(a[b] for a,b in zip(lists,keys,strict=True))
    return out


def contract(poly,operators,p):
    """Evaluate a copy contraction on arbitrary commutant coefficients mod p."""
    return sum(c*prod(A[w[4*i:4*i+4]] for i,A in enumerate(operators))
               for w,c in poly.items()) % p


def binary_orbits(j):
    for a in range(j+1):
        for b in range(j-a+1):
            for c in range(j-a-b+1):
                yield (a,b,c,j-a-b-c)


if __name__=="__main__":
    for i,j in ((0,0),(1,0),(0,1)):
        P = pair(source,i,j)
        assert P == factor(i,j)
        print("f",i,j,"source terms",len(P),"target terms",len(pair(target,i,j)))
    print("odd determinant terms",len(determinant(source)))
