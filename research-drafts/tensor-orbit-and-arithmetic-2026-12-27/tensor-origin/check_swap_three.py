"""Finite exact checks of formulas in swap-three.tex. No solvers for group orbits."""
from itertools import combinations
from fractions import Fraction as F
from collections import Counter

N=130

def unit(a,p):
    v=0
    while a%p==0:
        v+=1
        a//=p
    return v,a%p

def nonsquare(t,p):
    t=F(t)
    assert t!=0
    if p==0:
        return t<0
    va,a=unit(t.numerator,p)
    vb,b=unit(t.denominator,p)
    return bool((va-vb)%2 or pow(a*b,(p-1)//2,p)!=1)

v=[(F(1),F(0))]
alpha=(1,0)
for n in range(N+1):
    c,s=v[-1]
    assert c*c+5*s*s==1
    a,b=alpha
    assert (a*a*F(1,301**n),a*b*F(1,301**n),b*b*F(1,301**n))==((1+c)/2,s/2,(1-c)/10)
    alpha=(11*a-30*b,6*a+11*b)
    v.append(((-59*c-660*s)/301,(132*c-59*s)/301))

slots=[]
for n in range(N):
    c,s=v[n]
    x=v[n+1][0]
    slots.append([
        (11,c,c-c*c),(0,x,-2*x*x),
        (11,c,c+2*c*c),(7,s,F(2,3)*s*s),
        (11,c,-c+3*c*c),(7,c,4*c*c)
    ])

totals=Counter()
edges=[set() for _ in range(N)]
for i,k in combinations(range(N),2):
    checks=[]
    for (p,a,b),(q,e,f) in zip(slots[i],slots[k]):
        assert p==q and a!=e and b!=f
        t=(b-f)/(a-e)
        checks.append(nonsquare(t,3) and nonsquare(t,p))
    row=i%2 if i%2==k%2 else 2
    assert checks[::2]==[r==row for r in range(3)]
    passes=any(a and b for a,b in zip(checks[::2],checks[1::2]))
    target=[v[i+1][0]+v[k+1][0]>0,nonsquare(i+k,3),k%2==1][row]
    totals[('EE','OO','EO')[row],target]+=1
    assert target==passes,(i,k,target,checks)
    if passes:
        edges[i].add(k)
        edges[k].add(i)
print('All',sum(totals.values()),'unordered pairs among',N,'samples verified by exact divided differences and local tests.')
for k in sorted(totals):
    print(*k,totals[k])

for u,v in combinations(range(1,43,2),2):
    # Check odd-row incomparable on a sufficiently long segment.
    A={k for k in range(1,1000,2) if k not in (u,v) and nonsquare(u+k,3)}
    B={k for k in range(1,1000,2) if k not in (u,v) and nonsquare(v+k,3)}
    assert A-B and B-A
print('Odd-row separation verified for all pairs of odd indices in [1,41], using probes in [1,999].')
