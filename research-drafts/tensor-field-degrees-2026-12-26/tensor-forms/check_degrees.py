"""Exact checks for the local degree algorithm and field/étale distinction."""
from itertools import combinations, product
from math import gcd
from random import Random
from sympy import Matrix
from degrees import (member, intersection, sumsets, positive_sums, local_disjoint,
                     local_type, splitting_monoid, trace_sets, restriction, monoid, transfer_vanishes)
from genus import Presentation
from localization import Diagram, orbit_sums
from trace_arrays import main as trace_check
from pathlib import Path


def progressions():
    r=Random(1123)
    for _ in range(120):
        def sample():
            return [(r.randrange(1,11),r.randrange(9)) for _ in range(r.randrange(1,5))]
        a,b=sample(),sample()
        def test(s):
            return {x for x in range(101) if member(x,s)}
        A,B=test(a),test(b)
        assert test(intersection(a,b))==A&B
        assert test(sumsets(a,b))=={x+y for x in A for y in B if x+y<=100}
        closure=set(A)
        for x in range(1,101):
            if any(x-j in closure for j in A):
                closure.add(x)
        assert test(positive_sums(a))==closure
    print("120 pairs of progression lists, all degrees 0 through 100")


def cyclic_labels():
    count=0
    for j in range(1,4):
        for gens in combinations(range(1,12),j):
            m,x,y=trace_sets(gens)
            assert sum(d*z for d,z in x.items())==sum(d*z for d,z in y.items())
            for n in range(1,2*m+1):
                assert (restriction(x,gcd(m,n))==restriction(y,gcd(m,n)))==any(n%g==0 for g in gens)
                count+=1
    m,x,y=trace_sets([4,6])
    assert x=={1:13,12:1} and y=={1:1,4:3,6:2}
    assert restriction(x,2)!=restriction(y,2) and member(10,monoid([4,6]))
    print("Cyclic labels:",count,"degree tests for 231 generator lists")
    print("Degrees 4 or 6 as divisors: 10 works only with a product of fields")


def two_adic():
    # Q_2(zeta_8,sqrt(5)) contains all quadratic fields. Primitive wild
    # degrees 4 and 8 avoid it, as does the verified degree 6. Degrees
    # 12 and 24 follow by including the unramified cubic.
    choices=local_disjoint(2,1,8,[],{2:False,4:True,6:True,8:True,12:True,24:True})
    assert all(member(i,choices)==(i!=2) for i in range(1,1000))
    assert all(member(i,local_disjoint(3,1,4,[2],{}))==(i%2==1) for i in range(1,60))
    f=(0,1,2)
    d=Diagram(3,{f:8})
    def xor(t):
        return d.action(lambda h,x:x[h]^t)
    G=[xor(j) for j in [1,2,4]]
    # The rational prime 5 has decomposition subgroup of order at most
    # four. Prescribe split extensions there and at all cyclic witnesses.
    finite={2:G,41:[],5:[xor(1),xor(4)]}
    for i in range(1,8):
        finite['cyclic'+str(i)]=[xor(i)]
    real={'real':xor(2)}
    pr=Presentation(d.boundary,G,finite,real)
    wt={j:[1]+[0]*7 for j in [2,41]}
    vals=pr.from_weights(wt,2)
    cyc=[orbit_sums(8,[xor(i)[0]]) for i in range(8)]
    triv=xor(0)[0]
    opts={}
    for v,act in {**finite,'real':[real['real']]}.items():
        allowed={2:choices,41:((1,1),)}.get(v,((1,0),))
        opts[v]=[local_type(8,[g[0] for g in act],[triv],allowed)]
    # These prescribed types already attain all even degrees >=4.
    # The degree-two obstruction is proved for every completion in §5.
    ans=splitting_monoid(pr,vals,2,cyc,opts)
    assert all(member(i,ans)==(i>=4 and i%2==0) for i in range(1,501))
    print("Dyadic construction, attainable positive degrees:",ans)


def hidden():
    faces=list(combinations(range(4),3))
    d=Diagram(4,{f:2 for f in faces})
    def move(s,t):
        return d.translation(dict(zip(faces,[s,t,s+t,s])))
    ident,a,b,c=[move(*v) for v in [(0,0),(1,0),(0,1),(1,1)]]
    finite={'split':[],13:[a],17:[b],5:[c]}
    real={'real':ident}
    pr=Presentation(d.boundary,[a,b],finite,real)
    zero=pr.restrictions((0,)*pr.dim,2)
    lifts=list(pr.lifts(zero,2))
    assert len(lifts)==2
    char,=[v for v in lifts if any(v)]
    cyc=[orbit_sums(8,[g[0]]) for g in [ident,a,b,c]]
    # Every local test is zero; dropping the common boundary would accept 1.
    options={v:[local_type(8,[g[0] for g in act],[ident[0]],[(1,0)])]
             for v,act in {**finite,'real':[ident]}.items()}
    assert splitting_monoid(pr,char,2,cyc,options)==((2,2),)
    forced=[([(options[v][0],((1,1),))],None) for v in pr.places]
    for n in range(1,7):
        # Check the transfer directly, without using period divisibility.
        transfer=transfer_vanishes(pr,Matrix(1,pr.dim,char),2,cyc,forced,n)
        assert transfer==(n%2==0)
    # Add a field at a nonsplit place changing its local subgroup to 1,
    # and let the archimedean place use either one or two real dimensions.
    options[13].append(local_type(8,[],[ident[0],a[0]],[(1,0)]))
    options['real'].append(local_type(8,[],[ident[0]],[(2,0)]))
    assert splitting_monoid(pr,char,2,cyc,options)==((2,2),)
    print("Invisible tetrahedral difference: exact marked splitting degrees 2,4,6,...")
    print("Verified changing a local subgroup and taking a complex place")


if __name__=='__main__':
    progressions()
    cyclic_labels()
    two_adic()
    hidden()
    assert Path(__file__).with_name('degree-arrays.json').read_text()==trace_check()
