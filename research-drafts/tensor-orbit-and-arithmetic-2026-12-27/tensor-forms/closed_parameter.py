"""Interpolate at a closed parameter over Q, Tensor-Descent.

Weights apply directly to the polynomial outputs BEFORE dividing by P^e.
All polynomial arrays in exported examples use low-to-high integer or
numerator/denominator coefficients. SymPy works over the rationals.
"""
import argparse
import json
from pathlib import Path
from sympy import Poly, QQ, Rational, invert, symbols

from root_branches import Pair, polynomial_product

t = symbols('t')


def poly(f):
    if isinstance(f,(list,tuple)):
        return Poly.from_list(list(f)[::-1],t,domain=QQ)
    return Poly(f,t,domain=QQ)


def rat(a):
    a = Rational(a)
    return [int(a.p),int(a.q)]


def pack(g):
    return list(map(rat,poly(g).all_coeffs()[::-1]))


def interpolation(P,lam,e,j,L,points):
    """P monic irreducible, lam leading scalar mod P, L normalized degree."""
    P,lam = poly(P),poly(lam)
    if P.degree()<1 or P.LC()!=1 or not P.is_irreducible:
        raise ValueError("a monic irreducible parameter polynomial is needed")
    if j<1 or L<0 or e<0 or len(points)!=len(set(points)) or len(points)<=j*L:
        raise ValueError("need at least j*L+1 distinct parameters")
    inv = invert(lam,P)
    mult = poly(1)
    for _ in range(j):
        mult = (mult*inv).rem(P)
    Q = poly(polynomial_product(*[[-z,1] for z in points]))
    for z in points:
        if not P.eval(z):
            raise ValueError("exclude roots of P")
        H = Q.exquo(poly(t-z))
        b = (H*mult).rem(P).nth(0)/H.eval(z)/P.eval(z)**(e*j)
        yield z,b


def cubic():
    P = poly([9,9,0,3,6,3,1])
    omega = (poly(t**3-3*t-3)*invert(poly(3*t**2+3*t),P)).rem(P)
    alpha = poly(t)-omega
    roots = [(alpha*omega**i).rem(P) for i in range(3)]
    return P, roots

def example(q,j):
    """The branch target c=2, P=t^q-2. All exponents q>=2 are allowed."""
    if j<1:
        raise ValueError("j must be positive")
    A = Pair(q)
    P = poly([-2]+[0]*(q-1)+[1])
    b = A.n[-2]
    e = 3*q
    factors = [poly(1)]*A.m
    for i in A.n:
        factors[A.v[i]] = P**i * (poly(t**i) if i<q else 2)
        factors[A.u[i]] = P**i
    factors[3] = P**q
    D = P**q * poly(t**b)
    direct = [D*f for f in factors]
    inverse = [D.exquo(f) for f in factors]
    left = [D]+direct+inverse+[D,D]+inverse+direct+[D,D]
    right = [D]+inverse+direct+[D,D]+direct+inverse+[D,D]
    assert len(left)==len(right)==A.N
    L = 3*b+q+1
    lam = poly(t**(3*b)).rem(P)
    data = A.certificate()
    data.update(parameter=pack(P),order=e,normalized_degree=L,scalar=pack(lam),
                input_diagonal=list(map(pack,left)),
                output_diagonal=list(map(pack,right)),power=j,
                samples=[[x,rat(y)] for x,y in
                         interpolation(P,lam,e,j,L,list(range(1,j*L+2)))])
    return data

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q",type=int)
    parser.add_argument("j",type=int)
    parser.add_argument("--write",type=Path)
    opt = parser.parse_args()
    certificate = example(opt.q,opt.j)
    print("order",certificate["order"],"residue degree",opt.q,
          "cost",opt.q*(certificate["order"]+1),"weights",len(certificate["samples"]))
    if opt.write:
        opt.write.write_text(json.dumps(certificate,separators=(",",":"))+"\n")
