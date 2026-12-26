"""Literal checks of the two-prime argument in Tensor-Bounds §5.

C = (C36 x C3) semidirect C2. The involution always inverts C3 and
optionally inverts C36. A = C36 and Q = S3. Work on two four-dimensional
modules over F37. Every matrix is monomial, so powers of a primitive root
of order 36 suffice. Determinant-normalizing scalars use formal roots of
order 288 over the algebraic closure. All exponents are exact.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from check_field_lattices import tables
from field_lattices import crt
from check_spectra import rank_mod


def quotient_product(t,u):
    r,e = t
    s,f = u
    return ((r+(-1)**e*s)%3,(e+f)%2)


def orders(K):
    return len({x for x,t in K if t==(0,0)})


def image(K):
    return frozenset(t for x,t in K)


def lifts(K):
    return {t:min(x for x,u in K if u==t) for t in image(K)}


def primary(K,m):
    return frozenset((x%m,t) for x,t in K)


def mix_table(left,right,moduli):
    return {t:crt(moduli,[left[t],right[t]]) for t in left}


def combine(K,L):
    return frozenset((crt([4,9],[a,b]),t) for a,t in primary(K,4)
                     for b,u in primary(L,9) if t==u)


def run(invert):
    elements = list(product(range(36),product(range(3),range(2))))
    def op(g,h):
        a,t = g
        b,u = h
        return ((a+(-1)**(invert*t[1])*b)%36,quotient_product(t,u))
    _,_,data = tables(elements,op)
    subgroup = {frozenset(elements[g] for g in H):[elements[g] for g in data[H]]
                for H in data}
    primary_subs = {m:set(primary(H,m) for H in subgroup) for m in (4,9)}
    # Direct sums of two-dimensional blocks. Each A-weight has multiplicity >= 2.
    blocks = ((1,1),(5,0),(5,1),(1,0))
    weights = [a*(-1)**(invert*j)%36 for a,r in blocks for j in (0,1)]
    labels = sorted(set(weights))

    def move(i,t):
        return i*(-1)**(invert*t[1])%36

    @cache
    def arrow(g,j):
        """Image of basis vector j is zeta36**value times basis vector k."""
        a,(r,e) = g
        k = j^e
        value = (a*weights[k] + 12*r*blocks[k//2][1]*(-1)**(k%2))%36
        return k,value

    @cache
    def fixed(H):
        def dim(first):
            def equations():
                for g in subgroup[H]:
                    for j in range(first,first+4):
                        k,v = arrow(g,j)
                        row = {j:pow(2,v,37)}
                        row[k] = row.get(k,0)-1
                        yield row
            return 4-rank_mod(equations(),37)
        return dim(0),dim(4)

    @cache
    def mark_set(H):
        return frozenset(fixed(T) for T in subgroup if T<=H)

    @cache
    def commutant(H):
        # On each orbit of matrix units the invariant space has dimension
        # zero or one. Normalize its leading coefficient to one.
        todo = set(product(range(8),repeat=2))
        result = []
        while todo:
            b = min(todo)
            value = {b:0}
            queue = [b]
            consistent = True
            while queue:
                x,y = queue.pop()
                for g in subgroup[H]:
                    i,a = arrow(g,x)
                    j,c = arrow(g,y)
                    z = (value[x,y]+8*(a-c))%288
                    if (i,j) not in value:
                        value[i,j] = z
                        queue.append((i,j))
                    elif value[i,j]!=z:
                        consistent = False
            todo.difference_update(value)
            if consistent:
                result.append(value)
        return result

    def powers(i,t):
        if t[1]:
            assert not invert
            return [0,18]
        return sorted({arrow((0,t),j)[1] for j,w in enumerate(weights) if w==i})

    @cache
    def marks_profile(H,m):
        # Store the record of each primary subgroup separately. For any one
        # subgroup, lifts at distinct t may be chosen independently.
        family = set()
        for T in primary_subs[m]:
            if not T<=H:
                continue
            v = [tuple(all(i*a%m==0 for a,t in T if t==(0,0)) for i in labels)]
            for t in sorted(image(T)):
                allowed = frozenset(tuple((a*i+e)%m==0
                                   for i in labels if move(i,t)==i for e in powers(i,t))
                                   for a,u in T if t==u)
                v.append((t,allowed))
            family.add(tuple(v))
        return frozenset(family)

    def classes(H):
        k = orders(H)
        return {frozenset(j for j in labels if (i-j)%k==0) for i in labels}

    def orbit_lifts(H):
        todo = classes(H)
        while todo:
            rep = min(todo,key=min)
            other = {t:frozenset(move(i,t) for i in rep) for t in image(H)}
            todo.difference_update(other.values())
            yield rep, sorted(t for t,c in other.items() if c==rep), other

    def determinant_adjustment(c,t,a):
        ix = [j for j,w in enumerate(weights) if w in c]
        exponent = sum(arrow((a,t),j)[1] for j in ix)
        if t[1]:
            exponent += 18*(len(ix)//2)
        assert 8%len(ix)==0
        return (-(exponent%36)*(8//len(ix)))%288

    def normalizations(H,A):
        return {(c,t):determinant_adjustment(c,t,A[t])
                for c,P,_ in orbit_lifts(H) for t in P}

    def record(H,A,Z):
        k2,k3 = (orders(primary(H,m)) for m in (4,9))
        equalities = tuple((i-j)%k==0 for k in (k2,k3)
                           for i in labels for j in labels)
        cocycle,scalars = [],[]
        for c,P,_ in orbit_lifts(H):
            for t in P:
                dim = sum(w in c for w in weights)
                assert (dim*(Z[c,t]-determinant_adjustment(c,t,A[t])))%288==0
                for u in P:
                    v = quotient_product(t,u)
                    e = (A[t]+(-1)**(invert*t[1])*A[u]-A[v])%36
                    cocycle.append((Z[c,t]+Z[c,u]-Z[c,v]+8*e*min(c))%288)
                    assert (cocycle[-1]*dim)%288==0
                for i in sorted(c):
                    if move(i,t)==i:
                        scalars.append((Z[c,t]+8*i*A[t])%288)
        return (image(H),equalities,tuple(cocycle),tuple(scalars),
                marks_profile(primary(H,4),4),marks_profile(primary(H,9),9))

    def conjugator(H,A,Z,B,Y):
        phases = {}
        for c,P,other in orbit_lifts(H):
            todo = set(c)
            while todo:
                start = min(todo)
                for t in P:
                    i = move(start,t)
                    scalar = (Y[c,t]-Z[c,t]+8*i*(B[t]-A[t]))%288
                    assert phases.setdefault(i,scalar)==scalar
                    todo.discard(i)
            seen = {c}
            for t,target in sorted(other.items()):
                if target not in seen:
                    for i in c:
                        j = move(i,t)
                        phases[j] = (phases[i]+8*j*(B[t]-A[t]))%288
                    seen.add(target)
        return [phases[i] for i in weights]

    def transported(H,phase):
        def act(v):
            b = {(i,j):(z+phase[i]-phase[j])%288 for (i,j),z in v.items()}
            return {edge:(z-b[min(b)])%288 for edge,z in b.items()}
        return [act(v) for v in commutant(H)]

    assert len({pow(2,i,37) for i in range(36)})==36
    buckets = defaultdict(list)
    for H in subgroup:
        A = lifts(H)
        Z = normalizations(H,A)
        buckets[record(H,A,Z)].append((H,A,Z))
    checked = novel = moved = strict = 0
    for key,entries in buckets.items():
        best = combine(max(entries,key=lambda e:len(primary(e[0],4)))[0],
                       max(entries,key=lambda e:len(primary(e[0],9)))[0])
        assert best in subgroup
        for H,_,_ in entries:
            assert len(best)%len(H)==0
            strict += len(best)>len(H)
        for (H,A,Z),(K,B,Y) in product(entries,repeat=2):
            L = combine(H,K)
            assert L in subgroup
            F = mix_table(A,B,[4,9])
            W = mix_table(Z,Y,[32,9])
            assert all((a,t) in L for t,a in F.items())
            assert record(L,F,W)==key
            assert mark_set(H)==mark_set(L)
            phase = conjugator(H,A,Z,F,W)
            assert transported(H,phase)==commutant(L)
            checked += 1
            novel += L!=H and L!=K
            moved += commutant(H)!=commutant(L)
    print("Inversion" if invert else "Central", "C36:",
          len(subgroup),"subgroups,",len(buckets),"records,",checked,"mixes,",
          novel,"new combinations,",moved,"changed commutants,",strict,"strict reductions")
    expected = ((562,82,11022,6372,9396,0) if invert else (90,73,130,4,0,17))
    assert (len(subgroup),len(buckets),checked,novel,moved,strict)==expected
    return moved,strict


def check():
    central,inversion = run(False),run(True)
    assert central[1]>0 and inversion[0]>0


if __name__=="__main__":
    check()
