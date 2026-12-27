"""Independent checks for Tensor-Cubes, pure Python exact arithmetic."""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
from random import Random

from subset_cubes import main_nodes, profile, cubes, convolve, gamma, bounds, optimum


def characters(j):
    return [[sum((-1)**i*comb(w,i)*comb(j-w,b-i) for i in range(b+1))
             for b in range(j+1)] for w in range(j+1)]


def parity():
    total = 0
    for j in range(1,32):
        h = characters(j)
        for r in range((j+1)//2):
            for w in range(0,2*r+1,2):
                assert sum(h[w][b]*gamma(j,r,b) for b in range(r+1))==int(w==0)
                total += 1
    print("even-weight tests",total)


def raw(j,m):
    table = profile(j,m)
    rank = sum(comb(j,b)*len(row) for b,row in enumerate(table))
    q = (j+m)//3
    assert rank<=dict((t,x) for x,t,z in bounds(j))[m]
    d = 1<<j
    # Use binary coordinates as independent array entries, with no symmetry.
    y = [Q(0)]*(d**3)
    for w,v in cubes(table):
        for x in range(d):
            for t in range(d):
                block = (x*d+t)*d
                pair = w*v[x]*v[t]
                for z in range(d):
                    y[block+z] += pair*v[z]
    for i,t in enumerate(y):
        h,z = divmod(i,d)
        a,b = divmod(h,d)
        assert t==int((a|b|z)==d-1 and (a&b|b&z|a&z)==0)
    print("ordered cube check",j,m,q,rank,"terms",len(y),"entries")


def weak_compositions(n,d):
    if d==1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in weak_compositions(n-i,d-1):
            yield (i,)+rest


def test_types(j,m,p=0):
    if p:
        from ternary_field import field, select
        z,nodes = list(select(m)),field[:3*j+1]
        print("field size",len(field))
    else:
        z = nodes = None
    table = profile(j,m,z,nodes)
    h = characters(j)
    base,common,single = main_nodes(j,m,z)
    rank = sum(comb(j,b)*len(row) for b,row in enumerate(table))
    @lru_cache(None)
    def row(a,b,c):
        return [sum(w*t[a]*t[b]*t[c] for w,t in channel) for channel in table]
    @lru_cache(None)
    def eval_at(a,b,c,d):
        return sum(x*y for x,y in zip(row(a,b,c),h[d]))
    number = p_ex = t_ex = 0
    for data in weak_compositions(j,8):
        n,c0,b0,bc,a0,ac,ab,t = data
        a,b,c = sorted([a0+ac+ab+t,b0+bc+ab+t,c0+ac+bc+t])
        d = a0+b0+c0+t
        expected = int(a0+b0+c0==j)
        assert eval_at(a,b,c,d)==expected
        if d==j:
            x = sum(w*y[a]*y[b]*y[c] for w,y in base)
            assert x==common[t]+single[a0]+single[b0]+single[c0]
            p_ex += int(x!=expected and t==0)
            t_ex += int(x!=expected and t>0 and common[t]!=0)
        number += 1
    assert number==comb(j+7,7)
    print("types",j,m,rank,"terms",number,"classes",8**j,"ordered entries")
    print("  nonzero main term errors on valid partitions / with large triple overlap",
          p_ex,t_ex)


def tests():
    rng = Random(511207)
    for j in (3,5,7,8):
        m = next(bounds(j))[1]
        table = profile(j,m)
        d = 1<<j
        a,b = [[rng.randint(-9,9) for _ in range(d)] for _ in range(2)]
        expected = [sum(a[i]*b[s-i] for i in range(d) if i&s==i) for s in range(d)]
        assert convolve(table,a,b)==expected
        print("rational subset convolution",j,d,"coordinates correct")


if __name__=="__main__":
    parity()
    raw(3,6)
    raw(4,8)
    tests()
    for j in [5,7,9,11,13,15]:
        test_types(j,next(bounds(j))[1])
    test_types(9,6,3)
    print("j m q upper bound divided by j 2^j")
    for j in [16,32,64,100,256,1024,4096,10000]:
        v,m,q = optimum(j)
        print(j,m,q,format(v/(j<<j),".9f"))
