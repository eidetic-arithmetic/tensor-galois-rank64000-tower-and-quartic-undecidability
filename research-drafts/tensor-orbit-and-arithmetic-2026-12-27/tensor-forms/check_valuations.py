"""Replay every polynomial coefficient over the displayed number fields."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

from valuation_tables import example


@lru_cache(None)
def multiply(x,y):
    if len(x)==2:
        return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    out = [0]*6
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            r = i%3+j%3
            h = i//3+j//3
            out[r%3+3*(h%2)] += a*b*(2 if r>=3 else 1)*(-3 if h==2 else 1)
    return tuple(out)


def check_field(data,cert):
    n,q = data["side"],cert["remaining_degree"]
    deg = 2 if n==33 else 6
    unit = (1,)+(0,)*(deg-1)
    zero = (0,)*deg
    D = cert["denominator"]
    e = cert["minimum"]
    assert e==3*(3 if n==33 else 7)*q
    P,Q = defaultdict(list),defaultdict(list)
    coords = set()
    for tag,M in (("input",P),("output",Q)):
        for i,j,h,c in cert[tag]:
            assert 0<=i<n and 0<=j<n and h>=0 and len(c)==deg
            coords.update(l for l,t in enumerate(c) if t)
            a,b = (i,j) if tag=="input" else (j,i)
            M[a].append((b,h,tuple(c)))
    required = {1:set(range(deg)),deg:{0}}
    if deg==6:
        required.update({3:{0,3},2:{0,1,2}})
    assert coords==required[q]
    def add(s,k,c,u=1):
        s[k] = tuple(x+u*y for x,y in zip(s.get(k,zero),c,strict=True))
        if s[k]==zero:
            del s[k]
    # In this construction the output and input maps multiply to t^(2e/3) I.
    inverse = {}
    for a in range(n):
        for i,l,x in Q[a]:
            for j,r,y in P[a]:
                add(inverse,(i,j,l+r),multiply(x,y))
    assert inverse=={(i,i,2*e//3):(D*D,)+zero[1:] for i in range(n)}
    residual = {}
    for a,b,c,u in data["source"]["entries"]:
        for i,r,x in P[a]:
            for j,s,y in P[b]:
                for k,t,z in Q[c]:
                    add(residual,(i,j,k,r+s+t-e),multiply(multiply(x,y),z),u)
    for i,j,k,c in data["target"]["entries"]:
        add(residual,(i,j,k,0),unit,-c*D**3)
    assert residual and all(key[3]>0 for key in residual)
    shifts = sorted({key[3] for key in residual})
    target = {(33,2):[2,3],(33,1):[1,2],(81,6):[6,7],(81,3):[1,3,6],
              (81,2):[1,2,5],(81,1):[1,2]}
    assert shifts==target[n,q],shifts
    print("side",n,"remaining degree",q,"leading order",e,"error powers",shifts)
    return n**3


def tables():
    entries = 0
    for n in (33,81):
        data = json.loads(Path(f"valuation-{n}.json").read_text())
        assert data==example(n)
        for cert in data["maps"]:
            entries += check_field(data,cert)
    print("Leading coefficients checked, including zeros:",entries)

def profiles():
    from itertools import permutations
    from galois_orders import Atlas,orbits
    G = Atlas(permutations(range(3)))
    count = solves = 0
    # Each assignment is evaluated on every subgroup, independently of
    # the bound check, by all orbits of the disjoint union of transitive sets.
    for f in product(range(1,10),repeat=len(G.reps)):
        costs = [f[i] for i in G.labels]
        fixed = all(min(sum(costs[i] for i in U) for U in orbits([G.action[j] for j in H]))
                    ==f[G.cls[H]] for H in G.subgroups)
        assert G.valid(f)==fixed
        if fixed:
            count += 1
            _,_,answers = G.compile(f)
            solves += len(answers)
    print("S3 profiles in 1..9, admissible:",count,"of",9**4,"compiled solutions:",solves)
    for n in (3,4):
        group = Atlas(permutations(range(n)))
        f = group.read_all()
        assert len(set(f))==len(f)
        C,prog,readings = group.compile(f)
        active,closed = prog.skeleton(),prog.skeleton(False)
        for perm in prog.action:
            p = [0,1,2]+[t+3 for t in perm]
            assert {(p[i],p[j],p[k]) for i,j,k in active}==active
        for H,w in readings:
            exps = [0,0,0]+w
            assert {(i,j,k) for i,j,k in active if exps[i]+exps[j]==exps[k]}==closed
            assert all(exps[i]+exps[j]>=exps[k] for i,j,k in active)
            assert 3*max(w)==3*C*f[group.cls[H]]
        print("S"+str(n),len(group.subgroups),"subgroups,",len(f),"distinct classes,",
              len(active),"unmarked product entries, side",prog.side)


if __name__=="__main__":
    tables()
    profiles()
