"""Fieldwise disjunction of comparisons of finite separable algebras.

The inputs are integer structure constants on Q-vector spaces. Each
nonzero (i,j,h,c) entry means that e_i e_j has coefficient c at e_h.
The radical construction does not require commutativity. The example
also writes two rational multiplication tensors and their field maps.
"""
from dataclasses import dataclass, asdict
from itertools import product, permutations
import json
from pathlib import Path
from sympy import QQ, Poly, symbols
from sympy.polys.matrices import DomainMatrix


@dataclass
class Table:
    unit: list
    entries: list

    @property
    def n(self):
        return len(self.unit)


def split(n):
    return Table([1]*n, [[i,i,i,1] for i in range(n)])


def power(poly):
    """A quotient by a monic polynomial with coefficients in ascending order."""
    n = len(poly)-1
    if n < 1 or poly[-1] != 1:
        raise ValueError("expected a monic nonconstant polynomial")
    rows = [[1]+[0]*(n-1)]
    for _ in range(2*n-2):
        prev = rows[-1]
        rows.append([a-prev[-1]*b for a,b in zip([0]+prev[:-1],poly)])
    return Table(rows[0], [[i,j,h,c] for i,j in product(range(n),repeat=2)
                           for h,c in enumerate(rows[i+j]) if c])


def direct(tables):
    unit, entries = [], []
    for A in tables:
        o = len(unit)
        unit.extend(A.unit)
        entries.extend([i+o,j+o,h+o,c] for i,j,h,c in A.entries)
    return Table(unit,entries)


def matrix(A,r):
    return Table([int(i==j)*v for i,j in product(range(r),repeat=2) for v in A.unit],
        [[(i*r+j)*A.n+a,(j*r+k)*A.n+b,(i*r+k)*A.n+h,c]
         for i,j,k in product(range(r),repeat=3) for a,b,h,c in A.entries])


def conjunction(pairs):
    left,right = [],[]
    tag = 1
    for A,B in pairs:
        if A.n != B.n or A.n < 1:
            raise ValueError("each test needs nonzero algebras of equal dimension")
        left.append(matrix(A,tag))
        right.append(matrix(B,tag))
        # A.n bounds the degree over any simple center.
        tag = tag*A.n + 1
    return direct(left),direct(right)


def star(choices):
    """Basis order: source, then each algebra followed by its regular modules."""
    entries = [[0,0,0,1]]
    unit = [1]
    for m,A in enumerate(choices,1):
        b = len(unit)
        unit.extend(A.unit+[0]*(m*A.n))
        for t in range(m+1):
            o = b+t*A.n
            entries.extend([i+o,j+b,h+o,c] for i,j,h,c in A.entries)
            if t:
                entries.extend([0,i+o,i+o,1] for i in range(A.n))
    return Table(unit,entries)


def words(t, parity):
    return [w for w in product((0,1),repeat=t) if sum(w)%2==parity]


def disjunction(pairs):
    if not pairs or any(A.n != B.n or A.n < 1 for A,B in pairs):
        raise ValueError("a nonempty list of equal-dimension nonzero tests is required")
    return tuple(direct(star([pair[bit] for pair,bit in zip(pairs,w)])
                        for w in words(len(pairs),par)) for par in (0,1))


def lift_form(dimensions, entries, alternating=False):
    """Sparse symmetric or alternating encoding, Tensor-Spectra §6.

    Entries have form (i,j,k,c) for a trilinear tensor on three spaces.
    Return the output dimension, an iterator over nonzero entries and
    the ranges of the three U, P and Q families.
    """
    if len(dimensions)!=3 or min(dimensions)<1:
        raise ValueError("three nonzero input spaces required")
    families = [[],[],[]]
    total = 0
    r = sum(dimensions)
    for group, sizes in zip(families, (dimensions,
            [(r+1)*2**i for i in range(3)],
            [(r+1)*2**i*d for i,d in enumerate(dimensions)])):
        for size in sizes:
            group.append(range(total,total+size))
            total += size
    U,P,Q = families

    def blocks():
        for a,b,c,t in entries:
            yield U[0][a],U[1][b],U[2][c],t
        for i in range(3):
            for a,x in enumerate(U[i]):
                for b,y in enumerate(P[i]):
                    yield x,y,Q[i][a*len(P[i])+b],1

    def extend():
        for a,b,c,t in blocks():
            for i,j,k in permutations((a,b,c)):
                odd = ((i>j)+(i>k)+(j>k))%2
                yield i,j,k,(-t if alternating and odd else t)
    return total,extend(),families


def field(poly):
    x = symbols('x')
    return QQ.alg_field_from_poly(Poly(sum(c*x**i for i,c in enumerate(poly)),x))


def coeffs(x):
    return [str(q) for q in reversed(x.rep)]


def certificate(pairs,index,poly):
    """Evaluation and interpolation for the two cyclic examples."""
    K = field(poly)
    z = K.unit
    if index==0:
        roots = [z,-z]
    else:
        roots = [z,z**2-K(2),K.one-z-z**2]
    n = len(roots)
    matrix_data = [[a**i for i in range(n)] for a in roots]
    forward = DomainMatrix(matrix_data,(n,n),K)
    reverse = forward.inv()
    out = []
    t = len(pairs)
    size = 1 + sum((j+2)*A.n for j,(A,B) in enumerate(pairs))
    for count,w in enumerate(words(t,0)):
        target = tuple(bit^(j==index) for j,bit in enumerate(w))
        b = size*words(t,1).index(target)
        a = size*count
        out.append([b,a,["1"]])
        o = 1
        for j,(A,B) in enumerate(pairs):
            if j==index:
                block = forward if w[j] else reverse
                vals = block.to_list()
            else:
                vals = [[K(int(x==y)) for y in range(A.n)] for x in range(A.n)]
            for _ in range(j+2):
                for x,y in product(range(A.n),repeat=2):
                    if vals[x][y]:
                        out.append([b+o+x,a+o+y,coeffs(vals[x][y])])
                o += A.n
    return dict(polynomial=poly, row_column_value=out)


def example():
    polys = [[-2,0,1],[-1,-2,1,1]]
    pairs = [(split(len(poly)-1),power(poly)) for poly in polys]
    X,Y = disjunction(pairs)
    return dict(format="zero-based [left,right,output,coefficient]. Field maps "
                       "[target,source,coefficients] use ascending power basis "
                       "and rational strings. Polynomials also ascend.",
                X=asdict(X),Y=asdict(Y),maps=[
                    certificate(pairs,i,poly) for i,poly in enumerate(polys)])


if __name__ == "__main__":
    result = example()
    Path("logic-28.json").write_text(json.dumps(result,separators=(',',':'))+'\n')
    print("Two site dimensions",len(result["X"]["unit"]),len(result["Y"]["unit"]))
    print("Nonzero structure constants:",*(len(result[k]["entries"]) for k in ("X","Y")))
