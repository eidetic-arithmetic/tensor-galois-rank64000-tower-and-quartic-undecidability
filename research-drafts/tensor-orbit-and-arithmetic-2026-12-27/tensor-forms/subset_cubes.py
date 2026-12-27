"""Rational permutation-equivariant cube decomposition of subset convolution.

A term (w,f) at mask size b represents, for every S of size b, the cube
with weight w of v_S[X]=(-1)^|X intersect S| f[|X|].  profile(j,m) produces
the lists by b without materializing the 2**j masks.  Use convolve below for
a small literal multiplication, or the CLI for rigorous rank upper bounds.
"""
from fractions import Fraction as Q
from math import comb, prod
from itertools import count


def bounds(j):
    """All admissible m through the first choice needing no tail corrections."""
    if j<1:
        raise ValueError("Use a positive power")
    total = 0
    sums = [0]
    term = 1
    for i in range(j+1):
        total += term
        sums.append(total)
        term = term*(j-i)//(i+1)
    for m in count(2,2):
        if (j+m)%3 or m<=j//2:
            continue
        q = (j+m)//3
        value = (m//2 << j) + 3*(3*j+1)*sums[max(0,j-q+1)]
        yield value,m,q
        if q>j:
            return


def optimum(j):
    return min(bounds(j))


def main_nodes(j,m,z=None):
    if m%2 or (j+m)%3 or m<=j//2:
        raise ValueError("Use even m>j/2 with j+m divisible by 3")
    q = (j+m)//3
    assert j//2 < q < m
    if z is None:
        z = [Q(a) for a in range(2,2+m//2)]
    if len(z)!=m//2 or not all(z):
        raise ValueError("Need m/2 nonzero representatives")
    u = [a*a for a in z] + [1/(a*a) for a in z]
    d = [prod(a-b for b in u if a!=b) for a in u]
    if len(set(u))!=len(u):
        raise ValueError("Squares and their inverses must be distinct")
    base = []
    for a,b,c in zip(z,u,d):
        base.append((-1/(b*c*a**j), [a**h-b**q/a**h for h in range(j+1)]))
    def moment(h):
        return -sum(b**h/c for b,c in zip(u,d))
    common = [moment(t-1) for t in range(j+1)]
    single = [moment(t+m-1-q) for t in range(j+1)]
    assert common[0]==1 and not any(common[1:m]) and not any(single[:q])
    return base,common,single


def interpolate(deg,nodes=None):
    """Yield (lambda, coefficients of L_lambda) for degree <=deg."""
    if nodes is None:
        nodes = [Q(a) for a in range(1,deg+2)]
    if len(set(nodes))!=deg+1 or len(nodes)!=deg+1:
        raise ValueError("Need degree + 1 distinct nodes")
    p = [1]
    for v in nodes:
        p = [a-v*b for a,b in zip([0]+p,p+[0])]
    for v in nodes:
        div = [1]
        for a in p[-2:0:-1]:
            div.append(a+div[-1]*v)
        assert p[0]+v*div[-1]==0
        div.reverse()
        denom = sum(x*v**i for i,x in enumerate(div))
        yield v,[x/denom for x in div]


def gamma(j,r,b):
    """Weight of one Fourier mask of size b in the even-weight test."""
    if b>r:
        return Q(0)
    assert 0<=b<=r and 2*r<j
    k = j-b-r-1
    return Q(sum((-1)**a*comb(k,a)*2**(r-b-a)
                 for a in range(r-b+1)),4**r)


def profile(j,m=None,z=None,nodes=None):
    """Use Q by default. For other fields use field-element node lists."""
    if m is None:
        m = optimum(j)[1]
    q = (j+m)//3
    base,common,single = main_nodes(j,m,z)
    table = [[(w*(-1)**b/2**j,f) for w,f in base] for b in range(j+1)]
    if q>j:
        return table
    coeff = [[(-1)**(b+1)*gamma(j,r,b) for r in range(j-q+1)]
             for b in range(j-q+1)]
    for val,lag in interpolate(3*j,nodes):
        f = [val**a for a in range(j+1)]
        g = f[::-1]
        plus = [a+b for a,b in zip(f,g)]
        minus = [a-b for a,b in zip(f,g)]
        for b,row in enumerate(coeff):
            def weight(y):
                return sum(row[r]*y[j-r]*lag[2*r] for r in range(b,j-q+1))
            t,s = weight(common),weight(single)
            for w,h in [(t-s,g),(s/2,plus),(-s/2,minus)]:
                if w and any(h):
                    table[b].append((w,h))
    return table


def cubes(table):
    j = len(table)-1
    for mask in range(1<<j):
        for w,f in table[mask.bit_count()]:
            yield w,[(-1)**((x&mask).bit_count())*f[x.bit_count()]
                     for x in range(1<<j)]


def convolve(table,x,y):
    """Literal evaluation for small dimensions."""
    size = 1<<(len(table)-1)
    if len(x)!=size or len(y)!=size:
        raise ValueError("Vector length must equal 2^j")
    out = [0]*size
    def dot(v,x):
        return sum(a*b for a,b in zip(v,x))
    for w,v in cubes(table):
        c = w*dot(v,x)*dot(v,y)
        for i,t in enumerate(v):
            out[size-1-i] += c*t
    return out


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("j",type=int)
    p.add_argument("--emit",type=str,help="write rational profiles to this JSON file for a small j")
    p.add_argument("--m",type=int,help="override the bound-minimizing choice when emitting a profile")
    a = p.parse_args()
    value,m,q = optimum(a.j)
    print("best bound in this family, m, q, ratio to j 2^j")
    print(value,m,q,value/(a.j<<a.j))
    if a.emit:
        import json
        from pathlib import Path
        data = profile(a.j,a.m)
        Path(a.emit).write_text(json.dumps(data,default=str)+"\n")
        print("emitted cubes",sum(comb(a.j,i)*len(row) for i,row in enumerate(data)))
