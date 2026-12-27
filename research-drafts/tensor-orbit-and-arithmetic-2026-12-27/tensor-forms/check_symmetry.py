"""Replay degree identities and the finite-field functionals, Tensor-Symmetry."""
import json
from itertools import product
from pathlib import Path
from random import Random

from curve_functionals import Field, LevelTwo, check
from permutation_terms import (binary_orbits, contract, determinant, factor, pair,
                               source, target, times)


def split(poly, cut):
    """Test rank one over Z by the full rectangle and a pivot."""
    u = {w[:cut] for w in poly}
    v = {w[cut:] for w in poly}
    assert len(u)*len(v)==len(poly)
    key,c = next(iter(poly.items()))
    x,y = key[:cut],key[cut:]
    assert abs(c)==1
    left = {z:poly[z+y] for z in u}
    right = {z:c*poly[x+z] for z in v}
    assert all(poly[a+b]==left[a]*right[b] for a,b in product(u,v))
    return left,right


def value_at_identity(poly):
    return sum(c for x,c in poly.items() if not any(x[1::4]+x[2::4]))


def repeated(base,n):
    v = {(0,)*len(next(iter(base))):1}
    for _ in range(n):
        v = times(v,base)
    return v


def lower():
    assert len(source)==len(set(source))==9 and len(target)==7
    assert [w for w in source if w[0]+w[2]+(1-w[4])==1]==target
    assert all(w[0]+w[2]+(1-w[4])==2 for w in source if w not in target)
    A = {}
    for i,j in ((0,0),(1,0),(0,1)):
        A[i,j] = pair(source,i,j)
        assert A[i,j]==factor(i,j)
        assert pair(target,i,j)==(A[i,j] if i+j else {})
    B = determinant(source)
    assert value_at_identity(determinant(target))==1
    l,r = split(B,8)
    print("Paired factors",len(A[0,0]),"terms each. Odd determinant factors",len(l),len(r))
    rng = Random(190021)
    total = terms = mixed = 0
    for n,odd in ((1,False),(2,False),(3,False),(1,True)):
        power = 2*n+3*int(odd)
        tables = {}
        sides = {}
        for a in range(n+1):
            for b in range(n-a+1):
                U = times(times(repeated(A[1,0],a), repeated(A[0,1],b)),
                          repeated(A[0,0],n-a-b))
                if odd:
                    U = times(U,B)
                tables[a,b] = U
                sides[a,b] = split(U,8)
                terms += len(U)
        # Compare all coefficients to the common row and column factors,
        # retaining their relative signs, including on the two boundaries.
        x0,y0 = sides[0,0]
        u = next(i for i in x0 if abs(x0[i])==1)
        v = next(i for i in y0 if abs(y0[i])==1)
        for (a,b),U in tables.items():
            x,yy = sides[a,0]
            xx,y = sides[0,b]
            sign = x0[u]*xx[u]*y0[v]*yy[v]
            assert len(x)*len(y)==len(U)
            assert all(U[i+j]==sign*s*t for i,s in x.items() for j,t in y.items())
        for p in (2,3,5,101):
            ops = [{h:rng.randrange(p) for h in binary_orbits(power)} for _ in range(8)]
            M = {ij:contract(U,ops,p) for ij,U in tables.items()}
            for (a,b),v in M.items():
                assert (M[0,0]*v-M[a,0]*M[0,b])%p==0
                total += 1
                mixed += int(v!=0)
    print("Expanded integer coefficients",terms,"mixed-map evaluations",total,
          "nonzero",mixed)


def finite():
    for r,L in ((7,25),(8,43)):
        D = LevelTwo(r,L).certificate()
        data = json.loads(Path(f"curve-{r*r}.json").read_text())
        assert D==data
        n = check(data)
        assert 2*L+1>r*r
        print("Field",r*r,"genus",D["genus"],"order",L,"points",D["evaluations"],
              "terms",len(D["terms"]),"symmetric coefficients",n)
        # Descent: the first two sites use individual basis components,
        # and the last uses coefficient zero of their product with w*v.
        F = Field(r)
        p,h = (7,2) if r==7 else (2,6)
        count = 0
        out = []
        for _,_,w,v in D["terms"]:
            digits = [[x//(p**i)%p for x in v] for i in range(h)]
            for a,b in product(range(h),repeat=2):
                z = F.M[w][F.M[p**a][p**b]]
                last = [F.M[z][x]%p for x in v]
                if any(digits[a]) and any(digits[b]) and any(last):
                    out.append((digits[a],digits[b],last))
        # Exact ordered tensor check using bit planes across the summands.
        m = (p-1).bit_length()
        def planes(site):
            return [[sum(((term[site][i]>>b)&1)<<j for j,term in enumerate(out))
                     for b in range(m)] for i in range(L+1)]
        U,V,W = [planes(i) for i in range(3)]
        for a,x in enumerate(U):
            for b,y in enumerate(V):
                xy = [(i+j,u&v) for i,u in enumerate(x) for j,v in enumerate(y)]
                for c,z in enumerate(W):
                    coeff = sum((s&t).bit_count()<<(d+e) for d,s in xy for e,t in enumerate(z))
                    assert coeff%p==int(a+b+c==L)
                    count += 1
        print("Base",p,"terms after descent",len(out),"all ordered coefficients",count)


if __name__=="__main__":
    assert __debug__
    lower()
    finite()
