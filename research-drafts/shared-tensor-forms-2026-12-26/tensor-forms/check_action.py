"""Tests of Tensor-Action independent of numerical approximations."""
from collections import Counter
from itertools import product
from random import Random
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form as hnf
from action import compile_coset, match_products, parity_witnesses
from powers import convolution, power


def cosets():
    rng = Random(723)
    count=0
    for r in range(1,4):
        for _ in range(25):
            s = rng.randint(0,4)
            a = Matrix(r,s,[rng.randint(-3,3) for _ in range(r*s)])
            h = [rng.randint(-2,3) for _ in range(r)]
            compiled = compile_coset(a,h)
            lattice = hnf(a)
            for n in product(range(1,6),repeat=r):
                direct = hnf(a.row_join(Matrix(n)-Matrix(h)))==lattice
                assert compiled.contains(n)==direct
                count+=1
    print("Three-site realizations of 75 cosets:",count,"points vs independent Hermite reduction")


def relative_powers():
    rng = Random(395)
    checked=0
    meetings=0
    for m in [2,3,4,5,6]:
        def sample():
            return dict(Counter((rng.randrange(m),) for _ in range(rng.randrange(1,6))))
        for _ in range(64):
            a,b,r,s = sample(),sample(),sample(),sample()
            e = m if m%2==0 else 2*m
            j = rng.randint(1,5)
            for x,y in [(r,s),(power(b,j,(m,)),power(a,j,(m,))),(r,r)]:
                outcomes = []
                for i in range(1,3*e+3):
                    lhs = convolution(x,power(a,i,(m,)),(m,))
                    rhs = convolution(y,power(b,i,(m,)),(m,))
                    outcomes.append(lhs==rhs)
                    checked+=1
                good = [i for i,z in enumerate(outcomes,1) if z]
                if len(good)>=2:
                    meetings+=1
                    step = good[1]-good[0]
                    assert e%step==0
                    assert all(z==((i-good[0])%step==0) for i,z in enumerate(outcomes,1))
            c = sample()
            seen = []
            for i in range(1,e+2):
                p = power(c,i,(m,))
                seen.append(convolution(p,a,(m,))==convolution(p,b,(m,)))
            assert len(set(seen))==1
    print("Relative powers:",checked,"comparisons and",meetings,"repeated meeting patterns")
    print("320 repeated multipliers have identical kernels at all tested powers")


def four_sites():
    # Check a product isomorphism on the geometric basis at every site.
    def edge(t,j,f,g):
        return ((t,j,f,g),(t,j,f,g),(t,j,f),(t,j,g))
    def move(a,z):
        return (z[0]^(a&1),z[1]^((a>>1)&1))
    roots = (1,2)
    even,odd = parity_witnesses(2,False)
    blocks = match_products(roots,2,False)
    def color(t,j,b,source):
        y = (even if source else odd)[j]
        return ((roots[t]>>b)&1) | (((y>>b)&1)<<1)
    def shifted(t,j,f,g,source):
        return edge(t,j,move(color(t,j,0,source),f),move(color(t,j,1,source),g))
    def change(t,j,b,z):
        _,k = blocks[t,j]
        x,y = color(t,j,b,True),color(t,k,b,False)
        if x==y:
            return z
        assert {x,y}=={1,3}
        return z[0],z[0]^z[1]
    maps = [dict() for i in range(4)]
    seen = set()
    for t,j in product(range(2),repeat=2):
        _,k = blocks[t,j]
        for f,g in product(product(range(2),repeat=2),repeat=2):
            new_f,new_g=change(t,j,0,f),change(t,j,1,g)
            source,target = edge(t,j,f,g),edge(t,k,new_f,new_g)
            old_sigma = shifted(t,j,f,g,True)
            new_sigma = shifted(t,k,new_f,new_g,False)
            for i,d in enumerate(maps):
                assert d.setdefault(source[i],target[i])==target[i]
                assert d.setdefault(old_sigma[i],new_sigma[i])==new_sigma[i]
            seen.add(target)
    assert len(seen)==64
    assert [len(d) for d in maps]==[64,64,16,16]
    assert all(len(set(d.values()))==len(d) for d in maps)
    print("Four sites: 64 product entries matched by equivariant site permutations of sizes 64,64,16,16")


def forests():
    rows=0
    for r in range(1,5):
        pos,neg=parity_witnesses(r)
        assert pos.count(0)==2 and neg.count(0)==1
        for roots in product(range(1<<r),repeat=3):
            left = Counter(a|b for a in roots for b in pos)
            right = Counter(a|b for a in roots for b in neg)
            assert (left==right)==(0 not in roots)
            if left==right:
                match_products(roots,r)
            rows+=1
    print("Nested binary trees with three rational roots:",rows,"conditional choice lists")


if __name__=='__main__':
    cosets()
    relative_powers()
    four_sites()
    forests()
