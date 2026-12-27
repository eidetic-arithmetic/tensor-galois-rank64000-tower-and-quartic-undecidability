"""Exact rational verification of the coefficient-algebra construction."""
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, lcm
from random import Random

from check_subset_cubes import weak_compositions, characters
from field_convolution import (cover_weights, evaluate, mod, mul, solve, times, root, sample_data,
                               profiles, direct, convolve, quadratic, upper)


def integerize(table):
    """Clear denominators before the large entry test."""
    temp = []
    @lru_cache(None)
    def clear(key):
        den = lcm(*(x.denominator for row in key for x in row))
        flat = [int(x*den) for row in key for x in row]
        return den,flat
    for ch in table:
        new = []
        for w,a,b,c in ch:
            x,p = clear(tuple(a))
            y,q = clear(tuple(b))
            z,r = clear(tuple(c))
            new.append((w/(x*y*z),p,q,r))
        temp.append(new)
    den = lcm(*(w.denominator for ch in temp for w,*_ in ch))
    return den,[[(int(w*den),p,q,r) for w,p,q,r in ch] for ch in temp]


def check_table(g,j,m,grid,target_function=None):
    d = len(g)-1
    data,pair = profiles(g,j,m,grid,target_function)
    assert all(a is b and a is c for row in data for w,a,b,c in row)
    if target_function is not None:
        assert tuple(pair[0])==tuple(target_function)
    for ch in data:
        keys = Counter((w,id(a),id(b),id(c)) for w,a,b,c in ch)
        assert all(keys[w,y,x,z]==c and keys[w,y,z,x]==c for (w,x,y,z),c in keys.items())
    q,main,moment,_ = sample_data(g,j,m,grid,target_function)
    den,table = integerize(data)
    h = characters(j)
    @lru_cache(None)
    def row(a,b,c):
        return tuple(sum(w*x[a]*y[b]*z[c] for w,x,y,z in channel)
                     for channel in table)
    @lru_cache(None)
    def target(i):
        # Multiply in the stated quotient ring first. Pairing with the unit.
        return sum(x*y for x,y in zip(pair[0],mod(g,(0,)*i+(1,))))*den

    n = 0
    for counts in weak_compositions(j,8):
        zero,p2,p1,w12,p0,w02,w01,t = counts
        a,b,c = p0+w02+w01+t,p1+w12+w01+t,p2+w12+w02+t
        r = p0+p1+p2+t
        for x,y,z in product(range(d),repeat=3):
            i,k,l = sorted([a*d+x,b*d+y,c*d+z])
            result = sum(u*v for u,v in zip(row(i,k,l),h[r]))
            assert result==(target(x+y+z) if p0+p1+p2==j else 0)
            n += 1
    assert n==comb(j+7,7)*d**3
    # Test also the reflected terms and signs before the correction.
    pre = 0
    for a,b,c,t in weak_compositions(j,4):
        for i,l,r in product(range(d),repeat=3):
            val = sum(w*y[a+t][i]*y[b+t][l]*y[c+t][r] for w,y in main)
            total = i+l+r
            rhs = moment[t][total]
            for p,x in [(a,i),(b,l),(c,r)]:
                rhs += (-1)**(total-x)*moment[p+m-q][total]
            assert val==rhs
            pre += 1
    print("d,j,m,q,sample pairs",d,j,m,q,len(grid))
    print("initial identities",pre,"all classes checked",n,"ordered entries",8**j*d**3)
    rank = sum(comb(j,b)*len(row) for b,row in enumerate(data))
    bound = upper(d,j,m,target_function is not None)
    assert rank<=bound
    print("weighted cubes",rank,"bound",bound)
    return data,pair


def thickening():
    g = (Q(-2),Q(0),Q(0),Q(1))
    gg = mul(g,g)
    def target(p):
        deriv = tuple(i*x for i,x in enumerate(p) if i)
        return mod(g,p)+mod(g,deriv)
    vectors = [tuple(Q(i==l) for i in range(6)) for l in range(6)]
    mat = [target(v) for v in vectors]
    solve(mat,vectors[0])
    for a,b in product(vectors,repeat=2):
        x,y = target(a),target(b)
        c = times(g,x[:3],y[:3])
        h = times(g,x[:3],y[3:])
        k = times(g,x[3:],y[:3])
        assert target(times(gg,a,b))==c+tuple(u+v for u,v in zip(h,k))
    print("cubic thickening invertible, all 36 ordered products")
    return gg


def binary():
    from check_double import field
    j,b,d = 8,5,2
    a = next(t for t in field if all(x*x+x+t for x in field))
    g = (a,field[1],field[1])
    v,s = cover_weights(g,j,b,field[:d*(3*b-j)+3*d-2],field[:3*j+1],field[:3*d-2])
    count = 0
    for r in range(3*d-2):
        top = mod(g,[0]*r+[field[1]])[-1]
        moments = [[sum(w*x**l*y**r for w,x,y in row) for l in range(3*j+1)]
                   for row in (v,s)]
        for u in range(j+1):
            for l in range(u,3*u+1):
                got = sum(moments[int(c>b)][l]*comb(j-u,c-u) for c in range(u,j+1))
                assert got==(top if u==l==j else 0)
                count += 1
    print("GF(4096) over GF(64), modulus t^2+t+alpha, alpha code",a.i,
          "cover classes",count)


def run():
    rng = Random(43)
    g,pairs = quadratic()
    assert all(root(evaluate(g,x)/evaluate(g,-x)) for x in pairs)
    print("Q(sqrt 2), shift 7/3, sample pairs",len(pairs))
    data = check_table(g,5,4,pairs[:5])
    a,b = [[tuple(rng.randrange(4) for _ in range(2)) for _ in range(32)]
           for _ in range(2)]
    y = convolve(data,a,b)
    assert y==direct(g,a,b)
    print("32 subsets, output at the full set",*[str(t) for t in y[-1]])
    fixed = check_table(g,5,4,pairs[:6],(2,Q(14,3)))
    assert convolve(fixed,a,b)==y
    print("quadratic trace pairing and full multiplication verified")
    gg = thickening()
    check_table(gg,3,3,list(range(1,13)))
    check_table(gg,3,3,list(range(1,18)),(0,3,0,0,24,0))
    print("cubic trace of epsilon coefficient verified")


if __name__=="__main__":
    run()
    binary()
