"""Exact field constraints, including coincident kernels and small fields."""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
from check_field_lattices import tables, subspaces
from check_spectra import rank_mod
from check_mixing import check as check_mixing
from simultaneous import maximal, MultiProfile, literal_constraints


def rank(vectors,p):
    return rank_mod((dict(enumerate(v)) for v in vectors),p)


def plane_lists(signs):
    spaces = subspaces(3,3)
    points = list(product(range(3),repeat=3))
    def rho(v):
        return tuple((x*(-1)**a)%3 for x,a in zip(v,signs))
    stable = [S for S in spaces if all(rho(v) in S for v in S)]
    lines = [S for S in stable if len(S)==3]
    elements = list(product(range(2),points))
    def op(g,h):
        i,v = g
        j,w = h
        if i:
            w = rho(w)
        return ((i+j)%2,tuple((x+y)%3 for x,y in zip(v,w)))
    _,_,group = tables(elements,op)
    def fixed(v,g,K):
        dest = op(elements[g],(0,v))[1]
        return tuple((x-y)%3 for x,y in zip(dest,v)) in K

    # Direct marks of the affine actions on V/K, then all subgroup restrictions.
    counts = {K:{H:sum(all(fixed(v,g,K) for g in gens) for v in points)//len(K)
                  for H,gens in group.items()} for K in lines}
    signatures = {K:{H:tuple(counts[K][T] for T in group if T<=H) for H in group}
                  for K in lines}
    vectors = {K:next(v for v in K if any(v)) for K in lines}
    def eigen(v):
        return 0 if v==rho(v) else 1
    total = misses = 0
    for s in (2,3,4):
        for kernels in combinations(lines,s):
            gens = [vectors[K] for K in kernels]
            n = rank(gens,3)
            base = Counter({j:rank([v for v in gens if eigen(v)==j],3) for j in (0,1)})
            rows = [list((base-Counter([eigen(v)])).elements()) for v in gens]
            formal = MultiProfile(2,rows,n)
            assert formal.by_matching()==formal.by_subgroups()
            found = {54//len(H) for H in group
                     if len({signatures[K][H] for K in kernels})==1}
            mins = {d for d in found if all(d==e or d%e for e in found)}
            # Direct simultaneous injectivity in V. Common I contributes 3-n.
            indices = []
            for cofactor,pool in [(1,stable),(2,spaces)]:
                if cofactor==1 and len({tuple(sorted(a)) for a in rows})>1:
                    # C2 fixed dimensions on quotient differ, hence inadmissible.
                    continue
                b = max(len(spaces[S]) for S in pool if all(len(S&K)==1 for K in kernels))
                indices.append(3**(3-b)*cofactor)
            exact = {d for d in indices if all(d==e or d%e for e in indices)}
            assert exact==mins
            expected = {3**u * a for u,a in formal.by_subgroups()}
            if mins!=expected:
                assert s==4
                misses+=1
            total += 1
    print(f"Simultaneous planes, signs {signs}: {total} lists, {misses} small-prime exceptions.")
    return misses


def lines():
    for p in (2,3,5,7):
        spaces = subspaces(p,2)
        lines = [S for S in spaces if len(S)==p]
        assert len(lines)==p+1 and all(len(K&L)==1 for K,L in combinations(lines,2))
        assert all(any(len(S&K)>1 for K in lines) for S in spaces if len(S)>1)
        assert all(all(len(L&K)==1 for K in lines if K!=L) for L in lines)
    print("The simultaneous bound is sharp at p+1 lines for p = 2,3,5,7.")


def counts():
    for s,h in [(3,1),(3,2),(3,3),(4,2),(5,2)]:
        out = []
        for faithful in (False,True):
            x = maximal(s,h,faithful)
            answer = x.by_matching()
            if h**s+h<=10:
                assert answer==x.by_subgroups()
            c = Counter(s*h-rank for rank,m in answer)
            for j in range(h+1):
                assert c[j]==(comb(h,j)**s*factorial(j)**(s-1) if faithful
                              else comb(h,j)*factorial(h)**(s-1))
            out.append(len(answer))
        print(f"{s} lists of rank {h}: {out[0]} kernel-matching and {out[1]} faithful minima.")


def dihedral():
    # D16 has two inequivalent 2D representations whose vector sets agree.
    elts = list(product(range(8),range(2)))
    def op(g,h):
        x,s = g
        y,t = h
        return ((x+(-1)**s*y)%8,(s+t)%2)
    _,_,groups = tables(elts,op)
    mats = {}
    for i,(r,t) in enumerate(elts):
        for a in (1,3):
            c,d = pow(2,a*r,17),pow(2,-a*r,17)
            mats[i,a] = (0,c,d,0) if t else (c,0,0,d)
    def fixed(H):
        def rows(a):
            for i in groups[H]:
                x,y,z,t = mats[i,a]
                yield {0:x-1,1:y}
                yield {0:z,1:t-1}
        return [2-rank_mod(rows(a),17) for a in (1,3,1)]
    def mul(A,B):
        a,b,c,d = A
        x,y,z,t = B
        return ((a*x+b*z)%17,(a*y+b*t)%17,(c*x+d*z)%17,(c*y+d*t)%17)
    def shared(H):
        best = 0
        for T in product(range(17),repeat=4):
            if all(mul(T,mats[i,1])==mul(mats[i,3],T) for i in groups[H]):
                a,b,c,d = T
                if (a*d-b*c)%17:
                    return 2
                best = max(best,int(any(T)))
        return best
    actual = literal_constraints(groups,(6,2),fixed,shared)
    assert actual==((4,2),(6,1))
    print("Three dihedral actions, common ranks by direct intertwiners:",actual)


if __name__=="__main__":
    lines()
    assert plane_lists((1,1,1))>0
    assert plane_lists((1,1,0))>0
    counts()
    dihedral()
    check_mixing()
