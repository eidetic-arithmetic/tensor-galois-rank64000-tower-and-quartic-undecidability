"""Fast independent replay of the example action for every census row.

A full recount is available as trace_groups.py. This verifier uses direct
permutation actions and small witness groups instead of quotient tables.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
import json
from math import factorial
from pathlib import Path


def mul(a,b):
    return tuple(a[j] for j in b)


def closure(gens,unit,op):
    seen,todo = {unit},[unit]
    while todo:
        a = todo.pop()
        for g in gens:
            b = op(a,g)
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return frozenset(seen)


def profile(n,gens):
    unit = tuple(range(n))
    assert all(tuple(sorted(a))==unit for a in gens)
    return closure(gens,unit,mul)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def pattern(n,gens):
    moves = [(inverse(g),h) for g,h in gens]
    todo = set(permutations(range(n)))
    orders = []
    while todo:
        a = todo.pop()
        orbit = closure(moves,a,lambda u,t:mul(t[1],mul(u,t[0])))
        todo.difference_update(orbit)
        orders.append(len(orbit))
    return tuple(sorted(d for d in set(orders) if all(d==e or d%e for e in orders)))


def power(g,m):
    z = tuple(range(len(g)))
    for _ in range(m):
        z = mul(g,z)
    return z


@lru_cache(None)
def identify(U):
    # The only non-elementary cases used here have order 60 or 120.
    order = len(U)
    if len([p for p in (2,3,5,7) if order%p==0])<=2 or order==42:
        return "solvable"
    assert order in (60,120),order
    n = len(next(iter(U)))
    one = tuple(range(n))
    D = profile(n,[g for g in U if power(g,5)==one])
    assert len(D)==60
    # Exhibit an embedding of D in S5 using conjugation on V4 subgroups.
    involutions = [g for g in D if g!=one and power(g,2)==one]
    v4 = list({frozenset((g,h,mul(g,h))) for g,h in combinations(involutions,2)
               if mul(g,h)==mul(h,g)})
    assert len(v4)==5
    def conjugation(g):
        return tuple(v4.index(frozenset(mul(g,mul(h,inverse(g))) for h in V)) for V in v4)
    assert len(set(map(conjugation,D)))==60
    if order==60:
        return "A5"
    if len(set(map(conjugation,U)))==120:
        return "S5"
    return "A5 x C2"


def replay(n,row):
    gens = [(tuple(a),tuple(b)) for a,b in row["generators"]]
    s = tuple(row["minima"])
    A = profile(n,[a for a,b in gens])
    B = profile(n,[b for a,b in gens])
    x = tuple(range(n))
    P = closure(gens,(x,x),lambda u,v:(mul(u[0],v[0]),mul(u[1],v[1])))
    m,r,q = row["orders"]
    assert len(A)==m and len(B)==r and len(P)*q==m*r
    assert pattern(n,gens)==s
    if s in ((36,90),(8,28,42),(720,)):
        # Explicit alternative realizations in the paper, including
        # the degree 720 regular splitting requirement of an S6 field.
        return "separate construction"
    a,b = identify(A),identify(B)
    if a==b=="solvable":
        return "solvable"
    assert q in (1,2)
    if q==2:
        assert "A5" not in (a,b)
        return "quadratic quotient"
    return "direct product"


def fano():
    # Linear generators on nonzero vectors over F2. Their induced actions
    # on the seven triples x+y+z=0 give the two sides of Gray XI section 11.
    lines = sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,8),2)})
    assert len(lines)==7
    gens = []
    for a,b in permutations((0,1,2),2):
        action = {i:i^(((i>>b)&1)<<a) for i in range(1,8)}
        points = tuple(action[i]-1 for i in range(1,8))
        flags = tuple(lines.index(tuple(sorted(action[i] for i in L))) for L in lines)
        gens.append((points,flags))
    assert len(profile(7,[g for g,h in gens]))==168
    assert pattern(7,gens)==(8,28,42)
    print("Part XI Fano pair, divisibility minima 8,28,42")


def check(items):
    assert [item["n"] for item in items]==list(range(1,8))
    kinds = Counter()
    for item in items:
        n = item["n"]
        counts = Counter()
        minima = [tuple(row["minima"]) for row in item["patterns"]]
        assert minima==sorted(set(minima))
        assert sum(z["weight"] for z in item["patterns"])==item["labelled"]
        for row in item["patterns"]:
            assert row["weight"]>0
            kinds[replay(n,row)]+=1
            counts[len(row["minima"])]+=1
        singles = {s[0] for s in minima if len(s)==1}
        missing = {315,560,630} if n==7 else set()
        assert singles=={d for d in range(1,factorial(n)+1) if factorial(n)%d==0}-missing
        assert max(counts)<=3
        print(f"n={n}, labelled subgroups {item['labelled']}, {counts[1]} singles, {counts[2]} pairs, {counts[3]} triples")
    print("Witness group tests",sorted(kinds.items()))
    fano()


if __name__=='__main__':
    check(json.loads(Path(__file__).with_name("trace-census.json").read_text()))
