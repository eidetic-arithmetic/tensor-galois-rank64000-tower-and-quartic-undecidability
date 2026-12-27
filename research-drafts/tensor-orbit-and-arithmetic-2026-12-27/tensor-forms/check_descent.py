"""Check the examples and the arithmetic interpolation rules of Tensor-Descent."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from sympy import invert

from closed_parameter import t, poly, interpolation, cubic, example


def unpack(v):
    return poly([F(*a) for a in v])


def check_rule(P,lam,e,j,L,weights):
    # Verify the equality on the monomial basis without using Lagrange polynomials.
    inv = invert(lam**j,P)
    f = [F(b)*F(P.eval(a))**(e*j) for a,b in weights]
    right = inv.rem(P)
    for n in range(j*L+1):
        assert sum(f)==right.nth(0)
        right = (right*poly(t)).rem(P)
        f = [x*a for x,(a,b) in zip(f,weights)]
    return j*L+1


def tensor(q,j):
    A = example(q,j)
    if (q,j)==(3,2):
        assert json.loads(Path("closed-3.json").read_text())==json.loads(json.dumps(A))
    left = list(map(unpack,A["input_diagonal"]))
    right = list(map(unpack,A["output_diagonal"]))
    P,lam = unpack(A["parameter"]),unpack(A["scalar"])
    w = [(z,F(*v)) for z,v in A["samples"]]
    L,e = A["normalized_degree"],A["order"]
    assert e==3*q and P.is_irreducible and all(not f.is_zero for f in left+right)
    assert all(f.eval(z)!=0 for f in left+right for z,b in w)
    div = P**e
    terms = {}
    high = 0
    for a,b,c,h in A["source"]:
        key = (a,b,c)
        out = (h*left[a]*left[b]*right[c]).exquo(div)
        high = max(high,out.degree())
        residue = out.rem(P)
        if not residue.is_zero:
            terms[key] = residue
    assert high == L
    assert terms == {(a,b,c):h*lam for a,b,c,h in A["target"]}
    return len(A["source"]),check_rule(P,lam,e,j,L,w)


def split_cubic():
    P,roots = cubic()
    a,b,c = roots
    assert P.is_irreducible and P.degree()==6
    coeffs = [poly(1),-(a+b+c), a*b+a*c+b*c,-a*b*c]
    assert [g.rem(P) for g in coeffs]==[poly(i) for i in [1,0,0,-2]]
    L = max(g.degree() for g in coeffs)
    j = 3
    samples = list(interpolation(P,1,0,j,L,list(range(L*j+1))))
    for words in product(range(4),repeat=j):
        v = 0
        for s,b in samples:
            for i in words:
                b *= coeffs[i].eval(s)
            v += b
        expected = 0 if set(words)&{1,2} else (-2)**words.count(3)
        assert v==expected
    print("Split binary cubic, degree budget",P.degree(),"curve bound",L,
          "cubic power terms",len(samples),"ordered words",4**j)


if __name__=="__main__":
    assert __debug__
    split_cubic()
    count = size = 0
    for q in range(2,9):
        hits,moments = tensor(q,2)
        count += hits
        size += moments
        print("q",q,"cost",q*(3*q+1),"power 2 terms",moments)
    print("Array coefficients",count,"moment identities",size)
    total = 0
    for P in map(poly,(t+2,t**2+3,t**3-2,t**5-7)):
        lam = poly(2*t**2+3*t-1)
        for e,j in product((0,1,4),(1,2,3,6)):
            L=4
            w = list(interpolation(P,lam,e,j,L,list(range(j*L+1))))
            total += check_rule(P,lam,e,j,L,w)
    print("Additional moments with general leading scalars",total)
