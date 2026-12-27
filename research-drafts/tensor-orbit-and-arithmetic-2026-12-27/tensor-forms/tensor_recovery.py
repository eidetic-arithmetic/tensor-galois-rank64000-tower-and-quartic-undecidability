"""Explicit constructions from Tensor-Recovery over the rationals."""
from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, prod

from field_convolution import solve


def tight_factor(n=None):
    """Normalized tight subrank. Use n=None for the limiting integral."""
    lo,hi = 1.e-4,8.
    for _ in range(60):
        x = (lo+hi)/2
        if n is None:
            mean = 1/x - 1/expm1(x)
            total = -expm1(-x)/x
        else:
            weights = [exp(-x*i/n) for i in range(n+1)]
            mean = sum(i*w for i,w in enumerate(weights))/(n*sum(weights))
            total = sum(weights)/(n+1)
        if mean>1/3:
            lo = x
        else:
            hi = x
    return x,total*exp(x/3)


def monomial_arc(basis,t):
    """Rank-d product interpolating the lower set at parameter t != 0.

    Output a list of triples of vectors (input, input, output).  Their sum
    specializes to multiplication modulo the complementary monomial ideal.
    """
    d = len(basis)
    assert len(set(basis))==d and t
    for a in basis:
        for i in range(len(a)):
            if a[i]:
                assert a[:i]+(a[i]-1,)+a[i+1:] in basis
    t = Q(t)
    rows = [[prod((t*y)**x for x,y in zip(a,b)) for a in basis] for b in basis]
    return [(r,r,solve(rows,[int(k==i) for k in range(d)])) for i,r in enumerate(rows)]


def radical_arc(d,t):
    """Unit and a square-zero ideal of codimension one."""
    t = Q(t)
    e = [[Q(i==k) for k in range(d)] for i in range(d)]
    yield e[0],e[0],[Q(1)]+[-1/t]*(d-1)
    for i in range(1,d):
        a = [x+t*y for x,y in zip(e[0],e[i])]
        yield a,a,[x/t for x in e[i]]


def moment_nodes(m):
    if m%2:
        raise ValueError("Need m even")
    zs = [Q(z) for z in range(2,2+m//2)]
    us = [z*z for z in zs]+[z**(-2) for z in zs]
    values = {u:-1/(u*prod(u-v for v in us if u!=v)) for u in us}
    return zs,values


def sampled_vectors(arc,j,m):
    """Return the main vectors by representative and the tensor moments.

    arc(u) must keep a consistent order of rank terms at u and 1/u.
    moment(t,None) gives M(u^t P(u)) as an array; moment(p,i) gives
    M(u^(m-q+p) Y_i(u)).  The correction interpolates their negatives.
    """
    q = (m+j)//3
    if 3*q!=m+j or q<=j/2:
        raise ValueError("Inadmissible size")
    zs,weights = moment_nodes(m)
    vecs = {u:list(arc(u)) for u in weights}
    d = [len(f) for f in vecs[zs[0]**2][0]]
    base = []
    for z in zs:
        u = z**2
        for pos,neg in zip(vecs[u],vecs[1/u],strict=True):
            base.append((weights[u]*z**(-j),
                         tuple(tuple(tuple(z**a*x - u**q*z**(-a)*y
                                           for x,y in zip(p,n))
                                     for a in range(j+1))
                               for p,n in zip(pos,neg))))
    def moment(k,slot):
        ans = {}
        for u,w in weights.items():
            val = w*u**(k+(m-q if slot is not None else 0))
            for pos,neg in zip(vecs[u],vecs[1/u],strict=True):
                v = [pos[i] if slot is None or slot==i else neg[i] for i in range(3)]
                for idx in product(*(range(x) for x in d)):
                    a = val*prod(v[i][t] for i,t in enumerate(idx))
                    ans[idx] = ans.get(idx,0)+a
        return {key:c for key,c in ans.items() if c}
    return base,moment


if __name__=="__main__":
    for n in (1,2,3,8,32,128,1024,None):
        x,v = tight_factor(n)
        print(n,format(x,".10f"),format(v,".10f"))
