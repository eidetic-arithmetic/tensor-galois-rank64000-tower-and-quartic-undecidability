"""Independent finite checks for Tensor-Lattices. No number-field packages."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

from field_lattices import FieldCost, PriceComparison, gaussian, reduce_branches
from trace_groups import all_subgroups

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"price-arithmetic"))
from prices import BoxFiber, boolean_prices, cut, edge


def subspaces(p,r):
    """All literal subspaces by vector adjoining."""
    def add(v,u,i):
        return tuple((a+i*b)%p for a,b in zip(v,u))
    universe = set(product(range(p),repeat=r))
    base = frozenset([(0,)*r])
    data, todo = {base:()},[base]
    while todo:
        U = todo.pop()
        for u in universe-U:
            T = frozenset(add(v,u,i) for v in U for i in range(p))
            if T not in data:
                data[T] = data[U]+(u,)
                todo.append(T)
    return data


def check_geometry():
    for p,r in [(2,3),(3,3),(3,4),(5,3)]:
        spaces = subspaces(p,r)
        sizes = Counter(map(len,spaces.values()))
        assert [sizes[i] for i in range(r+1)] == [gaussian(r,i,p) for i in range(r+1)]
        assert all(i%p==1 for i in sizes.values())
    pts = [next(v for v in U if any(v)) for U in subspaces(2,3) if len(U)==2]
    bases = 0
    for block in combinations(pts,3):
        totals = {tuple(sum(c*v[j] for c,v in zip(row,block))%2 for j in range(3))
                  for row in product(range(2),repeat=3)}
        bases += len(totals)==8
    assert bases==28
    print("Fano geometry: 7 atoms, 28 products equal the full tensor. Gaussian counts in four spaces.")


def tables(elements,operation):
    index = {g:i for i,g in enumerate(elements)}
    tab = [[index[operation(a,b)] for b in elements] for a in elements]
    inv = [row.index(0) for row in tab]
    conjugation = [[tab[row[j]][inv[i]] for j in range(len(elements))]
                   for i,row in enumerate(tab)]
    return tab,conjugation,all_subgroups(tab,conjugation)


def quotient_test(first,second,transitive):
    """Try every possible complementary H-set by subtracting transitive orbits.

    Marks on all subgroups are used, including subgroups where only the
    second set has fixed letters. Zero denominators impose no quotient
    value once the numerator has been checked.
    """
    if any((y and not x) or (x and y%x) for x,y in zip(first,second)):
        return False
    indices = [i for i,x in enumerate(first) if x]
    target = tuple(second[i]//first[i] for i in indices)
    candidates = {tuple(row[i] for i in indices) for row in transitive}
    candidates = [z for z in candidates if all(a<=b for a,b in zip(z,target))]

    @lru_cache(None)
    def search(rem):
        if not any(rem):
            return True
        i = next(i for i,t in enumerate(rem) if t)
        for z in candidates:
            if z[i] and all(a<=b for a,b in zip(z,rem)):
                if search(tuple(b-a for a,b in zip(z,rem))):
                    return True
        return False
    return search(target)


def cyclic(coeffs):
    """Group of order 54. Compute via all subgroups and all transitive H-sets."""
    vectors = list(product(range(3),repeat=3))
    elts = list(product(range(2),vectors))

    def op(g,h):
        i,v = g
        j,w = h
        return ((i+j)%2,tuple((a+(-1)**(i*c)*b)%3 for a,b,c in zip(v,w,coeffs)))
    _,conj,groups = tables(elts,op)
    subsets = [frozenset(i for i,b in enumerate(row) if b)
               for row in product(range(2),repeat=3)]
    marks = {}
    for A in subsets:
        points = [u for u in vectors if all(not u[i] for i in range(3) if i not in A)]
        fixes = [{u for u in points if all(op(g,(0,u))[1][i]==u[i] for i in A)}
                 for g in elts]
        marks[A] = {H:len(set(points).intersection(*(fixes[g] for g in gens)))
                    for H,gens in groups.items()}
    actual = {(A,B):set() for A,B in product(subsets,repeat=2)}
    calls = 0
    for H in groups:
        sub = sorted((T for T in groups if T<=H),key=len,reverse=True)
        # Each transitive H-set is H/T for one of these literal subgroups.
        transitive = set()
        for T in sub:
            row = tuple(sum(all(conj[h][g] in T for g in groups[K]) for h in H)//len(T)
                        for K in sub)
            transitive.add(row)
        signatures = {A:tuple(marks[A][K] for K in sub) for A in subsets}
        for A,B in actual:
            calls+=1
            if quotient_test(signatures[A],signatures[B],transitive):
                actual[A,B].add(len(elts)//len(H))

    def counts(A):
        return Counter(coeffs[i] for i in A)
    for (A,B),degrees in actual.items():
        cost = FieldCost(3,2,counts(A),counts(B),counts(A&B))
        computed = {3**u*s for u,s in cost.branches(general=True)}
        minimal = {d for d in degrees if all(d==e or d%e for e in degrees)}
        assert computed==minimal,(coeffs,A,B,computed,minimal)
        if cost.faithful:
            assert cost.branches()==cost.branches(general=True)
    print(f"C2 action {coeffs}: {len(groups)} subgroups, {calls} prescribed comparisons, all 64 degree sets checked")



def nonabelian():
    """All split subgroups for D8 (order eight) on two ternary planes."""
    G = list(product(range(4),range(2)))
    def op(u,v):
        return ((u[0]+(-1)**u[1]*v[0])%4,(u[1]+v[1])%2)
    _,_,subs = tables(G,op)
    plane = list(product(range(3),repeat=2))
    spaces = subspaces(3,4)
    def action(g,a,b):
        i,j = G[g]
        x,y = a
        if j:
            y = -y
        for _ in range(i):
            x,y = -y,x
        return ((x%3,y%3),((b[0]*(-1)**i)%3,(b[1]*(-1)**j)%3))

    def same(gens):
        # Match orbits by extending a candidate equivariant map from one point.
        unused,targets = set(plane),set(plane)
        while unused:
            a = min(unused)
            for b in sorted(targets):
                mapping, queue = {a:b},[a]
                valid = True
                while queue and valid:
                    x = queue.pop()
                    for g,s in gens:
                        u,v = action(g,x,mapping[x])
                        u = tuple((h+k)%3 for h,k in zip(u,s[:2]))
                        v = tuple((h+k)%3 for h,k in zip(v,s[2:]))
                        if u in mapping:
                            if mapping[u]!=v:
                                valid=False
                                break
                        else:
                            mapping[u]=v
                            queue.append(u)
                if valid and len(set(mapping.values()))==len(mapping):
                    unused.difference_update(mapping)
                    targets.difference_update(mapping.values())
                    break
            else:
                return False
        return True

    actual,predicted = [],[]
    count = 0
    for D in subs:
        dgens = [(g,(0,)*4) for g in subs[D]]
        for S,basis in spaces.items():
            if any(sum(action(g,v[:2],v[2:]),()) not in S for v in basis for g in subs[D]):
                continue
            count += 1
            if same(dgens+[(0,s) for s in basis]):
                actual.append((4-len(basis),8//len(D)))
        # For equal sizes the residual marks must be identical. Compute the
        # maximum common module as the maximum rank of a D-linear map.
        if any(sum(all(action(g,v,v)[0]==v for g in T) for v in plane)!=
               sum(all(action(g,v,v)[1]==v for g in T) for v in plane)
               for T in subs if T<=D):
            continue
        maxrank = 0
        for a,b,c,d in product(range(3),repeat=4):
            phi = {v:((a*v[0]+b*v[1])%3,(c*v[0]+d*v[1])%3) for v in plane}
            if all(phi[u]==w for v in plane for g in D for u,w in [action(g,v,phi[v])]):
                maxrank = max(maxrank,{1:0,3:1,9:2}[len(set(phi.values()))])
        predicted.append((4-maxrank,8//len(D)))
    assert reduce_branches(actual)==reduce_branches(predicted)
    print("Dihedral group of order 8:",count,"stable translation and subgroup choices, field multiples",
          sorted(3**u*t for u,t in reduce_branches(actual)))


def binary_price():
    model = PriceComparison([2]*5)
    even = {edge(*row):1 for row in product(range(2),repeat=5) if sum(row)%2==0}
    odd = {edge(*row):1 for row in product(range(2),repeat=5) if sum(row)%2==1}
    assert boolean_prices(even)==boolean_prices(odd)
    cost = model.cost(even,odd)
    assert cost.branches()==tuple([(16,q) for q in model.q]+[(32,1)])
    refs = model.references(even)
    assert model.tests(even,refs)==model.tests(odd,refs)==(0,)*5
    # Enumerate by the free zero slice and forced alternating line sums.
    solved = []
    for bit in (0,1):
        cells = {}
        for addr in sorted(product(range(2),repeat=5),key=sum):
            forced = {1-cells[addr[:j]+(0,)+addr[j+1:]] for j,u in enumerate(addr) if u}
            if not forced:
                forced.add(bit)
            assert len(forced)==1
            cells[addr] = forced.pop()
        solved.append({edge(*v):w for v,w in cells.items() if w})
    assert even in solved and odd in solved
    unflagged = sum(prod(gaussian(16,v,model.p) for v in t.values()) for t in solved)
    assert unflagged%model.p==2
    changed = 0
    all_edges = set(even)|set(odd)
    for e in even:
        for g in all_edges-{e}:
            y = Counter(even)
            y[e]-=1
            y[g]+=1
            pred = model.tests(y,refs)
            h = sum(dict(e)[i]!=dict(g)[i] for i in range(5))
            assert sum(pred)==(4 if h==1 else 5)
            assert model.cost(even,y).a-model.cost(even,y).c==1
            changed += 1
    print("Binary margins: q =",model.q,"p =",model.p,"branches (valuation, cofactor)",cost.branches())
    print("Flagged count 2, unflagged count has",unflagged.bit_length(),"bits and residue 2.")
    print("Rejected every one-label replacement:",changed)


def box_counts():
    cases = 0
    for a,b in [(2,3),(4,6),(4,7)]:
        fiber = BoxFiber([[a,b]],[1],[1,1])
        model = PriceComparison(fiber.sizes)
        base = fiber.encode([Fraction(1,a),0])
        rank = int(sum(base.values()))
        assert rank==sum(base.values())
        levels = {}
        for t in range(1,a*b+1):
            refs = model.references(base,t)
            # Check all occurrences in this graded family and the inverse
            # correspondence, without constructing degree p**(t*rank) arrays.
            assert all(sum(row.values())==t*rank for row in refs)
            for i in range(t//a+1):
                if (t-a*i)%b:
                    continue
                solution = (i,(t-a*i)//b)
                y = fiber.encode(solution,t)
                assert model.tests(y,refs)==(0,)*5
                assert fiber.decode(y,t)==solution
                levels[t] = levels.get(t,0)+1
                cases += 1
        if (a,b)==(4,7):
            assert 17 not in levels and levels[28]==2 and levels[4]==1
            print("4x+7y=t: base rank",rank,"prime",model.p,"levels 4,17,28 have counts 1,0,2.")
    print("Five exact degree tests on",cases,"positive-level box solutions")


def variance():
    from random import Random
    rng = Random(143)
    model = PriceComparison([2]*5)
    addresses = list(product(range(2),repeat=5))
    sites = sorted(set().union(*(edge(*row) for row in addresses)))
    sides = [frozenset(s for i,s in enumerate(sites) if (n>>i)&1)
             for n in range(2**len(sites))]
    values = {edge(*t):[cut({edge(*t):1},side) for side in sides] for t in addresses}
    cases,probes = 0,0
    for n in (1,2,5,20):
        for _ in range(12):
            a,b = [[rng.choice(addresses) for _ in range(n)] for j in (0,1)]
            left,right = Counter(edge(*v) for v in a),Counter(edge(*v) for v in b)
            fx = [sum(values[edge(*z)][i] for z in a) for i in range(len(sides))]
            fy = [sum(values[edge(*z)][i] for z in b) for i in range(len(sides))]
            rhs,lower,upper = 0,0,0
            cost = model.cost(left,right)
            for r in (2,4):
                for J in combinations(range(5),r):
                    s = prod(model.q[i] for i in range(5) if i not in J)
                    la = cost.least_exponent(s) - (cost.a-cost.c)
                    z = Counter(tuple(v[j] for j in J) for v in a)
                    z.subtract(tuple(v[j] for j in J) for v in b)
                    assert sum(abs(v) for v in z.values())==2*la
                    lower += 2*la
                    upper += 2*la*la
                    rhs += sum(v*v for v in z.values())
                    for coord in product(range(2),repeat=r):
                        assignments = dict(zip(J,coord))
                        arg = edge(*(assignments.get(i,0) for i in range(5)))
                        const = {model.label(arg):n}
                        observed = FieldCost(model.p,model.m,cost.left,const,{}).least_exponent(s)
                        assert 2*n-observed==sum(tuple(v[j] for j in J)==coord for v in a)
                        probes += 1
            assert lower<=rhs<=upper
            assert 256*sum((x-y)**2 for x,y in zip(fx,fy))==len(sides)*rhs
            if n==1:
                assert lower==upper
            cases += 1
    print("Variance identity:",cases,"pairs over",len(sides),"cuts each and",probes,"field probes")


if __name__=="__main__":
    check_geometry()
    for coefficients in [(1,1,1),(1,1,0),(1,0,0),(0,0,0)]:
        cyclic(coefficients)
    nonabelian()
    binary_price()
    box_counts()
    variance()
