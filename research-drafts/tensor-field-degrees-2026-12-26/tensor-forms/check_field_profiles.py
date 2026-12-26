"""Cross-checks for Tensor-Filters using exact G-set and array calculations."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, lcm
from pathlib import Path
from random import Random
import json
from sympy import divisors, factorint
from field_profiles import Profile, bottom, levels, sharp, two_visible
from field_lattices import splitting_prime
from quintic_fields import generate
from trace_orbits import verify
from check_field_lattices import tables


def check_quintics():
    x = json.loads(Path("quintic-fields.json").read_text())
    y = json.loads(Path("quintic-fields-certificate.json").read_text())
    assert generate()==(x,y)
    for w in y["witnesses"]:
        assert verify(x["left"],x["right"],w)
    # Use the literal permutations of the five roots. No weight or subgroup
    # criterion in this step. Try all 120 possible bijections on each subgroup.
    elts = list(product(range(4),range(5),range(5)))
    def op(A,B):
        a,x,y = A
        b,z,w = B
        return ((a+b)%4,(x+2**a*z)%5,(y+(-2)**a*w)%5)
    _,_,groups = tables(elts,op)
    act = [([(2**a*j+x)%5 for j in range(5)],
            [((-2)**a*j+y)%5 for j in range(5)]) for a,x,y in elts]
    good = Counter()
    for H,gens in groups.items():
        if any(all(perm[act[g][0][j]]==act[g][1][perm[j]]
                   for g in gens for j in range(5)) for perm in permutations(range(5))):
            good[100//len(H)] += 1
    mins = sorted(d for d in good if all(d==e or d%e for e in good))
    assert mins==y["minima"]==[10,25]
    assert Profile(4,[1],[3]).matchings()==((1,2),(2,1))
    print("Quintics:",len(groups),"literal subgroups, successful index counts",sorted(good.items()))
    print("Verified trace cubes over the explicit degree 10 and 25 fields.")


def check_small():
    total = 0
    for m,h in [(1,2),(2,3),(3,3),(4,3),(5,2),(6,2),(8,2),(9,2),(10,2),(12,2)]:
        rows = list(combinations_with_replacement(range(m),h))
        p = splitting_prime(m)
        for i,a in enumerate(rows):
            for b in rows[i:]:
                x = Profile(m,a,b)
                assert x.projections()==x.matchings()==x.field_cost(p).branches(general=True)
                total+=1
    print("Repeated-character and prime-power tests:",total,"comparisons by three methods")


def check_counts():
    for n in range(1,6):
        matches = []
        for faithful in (False,True):
            x = sharp(n,faithful)
            degrees = x.matchings()
            assert x.faithful==faithful
            if n<=3:
                assert x.projections()==degrees
            count = Counter(2*n-u for u,s in degrees)
            for k in range(n+1):
                wanted = comb(n,k)**2*factorial(k) if faithful else comb(n,k)*factorial(n)
                assert count[k]==wanted
            matches.append(len(degrees))
        print(f"Rank {n}: {matches[0]} kernel-matching and {matches[1]} faithful minima")


def check_bottom():
    total = 0
    for r in range(1,5):
        for factors in combinations(range(1,13),r):
            x,J = bottom(factors)
            assert x.faithful and x.m==2*lcm(*factors)
            weights = {e:i+1 for i,e in enumerate(J)}
            z,K = bottom(factors,weights)
            assert K==J
            for d in divisors(x.m):
                t = sum(2**(len(factorint(e))-1) for e in J if d%e==0)
                assert t==x.t(d)
                assert z.t(d)==sum(weights[e]*2**(len(factorint(e))-1)
                                     for e in J if d%e==0)
                assert (x.exponent(d)==x.h)==any(d%a==0 for a in factors)
                total += 1
    a = Profile(24,[1,11],[17,7])
    b,J = bottom([4,6])
    assert b.h==3 and J==[8,12]
    assert b.projections()==((3,4),(3,6),(4,3),(5,2),(6,1))
    assert a.matchings()==a.projections()==((2,4),(2,6),(3,3),(4,1))
    print("First-layer prescription:",total,"divisor checks. Optimal two-row example",a.matchings())


def check_levels():
    cases,probes = 0,0
    rng = Random(472638)
    for m in [1,2,6,12,18,24,30,36,60,72,105,120,180,210]:
        ds = divisors(m)
        for _ in range(20):
            # Construct monotone data by maxima on principal ideals.
            f = {k:0 for k in ds}
            for _ in range(6):
                a = rng.choice(ds)
                if a!=m:
                    h = rng.randint(1,5)
                    for d in ds:
                        if a%d==0:
                            f[d] = max(f[d],h)
            x,b,w = levels(m,f)
            assert x.faithful and x.h==max(1,w*f[1])
            for s in ds+[rng.randrange(1,10*m+1) for _ in range(8)]:
                assert x.exponent(s**b)==x.h+w*f[gcd(m,s)]
                probes+=1
            cases+=1
    x = two_visible()
    assert x.h==3
    for d in divisors(60):
        assert x.t(d**2)==3*(sum(d%a==0 for a in [4,3,5])>=2)
    print("Prescribed monotone tables:",cases,"instances,",probes,"degree probes.")
    print("Threshold at modulus 60: all squared projections checked with three rows.")
    for f in [{1:1,2:1},{1:0,2:1,4:0},{1:-1,2:0},{1:1,2:0,4:1}]:
        try:
            levels(max(f),f)
        except ValueError:
            continue
        raise AssertionError(f)


if __name__=="__main__":
    check_quintics()
    check_small()
    check_counts()
    check_bottom()
    check_levels()
