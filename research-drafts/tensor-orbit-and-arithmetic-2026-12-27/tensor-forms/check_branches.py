"""Replay characteristic-zero samples and test the orbit-size calculation."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import json

from exact_stabilizer import cube
from root_branches import Pair, read_power, remainder, value


def verify_changes(A,P,slots,s):
    m = A.m
    v,u = A.v,A.u
    factors = [F(1)]*m
    factors[v[1]],factors[u[1]] = F(s*value(P,s)), F(value(P,s))
    for i,j in A.add:
        for block,f in zip((v,u),slots[i+j]):
            factors[block[i+j]] = factors[block[i]]*factors[block[j]]/value(f,s)
    factors[3] = factors[u[A.q]]
    assert factors[v[A.q]] == A.c*factors[3]
    g = [1/x for x in factors]
    H = [1]+g+factors+[1,1]+factors+g+[1,1]
    M = {(i,j,k):c*H[k]/(H[i]*H[j]) for i,j,k,c in cube(A.law(True))["entries"]}
    edits = A.positions(P,slots)
    dst = {(i,j,k):c for i,j,k,c in cube(A.law(False))["entries"]}
    for key,f in edits.items():
        r = remainder(f,P)
        assert r == [dst.get(key,0)]+[0]*(len(P)-2)
        dst[key] = value(f,s)
    assert M == dst
    return len(M)


def replay(file,q,c,j):
    A = Pair(q,c)
    data = json.loads(Path(file).read_text())
    assert data==json.loads(json.dumps(A.certificate(j,c<0)))
    if j is None:
        return 0
    P,slots = A.quadratic() if c<0 else A.carry(q,c)
    terms = 0
    samples = [(s,F(*b)) for s,b in data["samples"]]
    for s,b in samples:
        terms += verify_changes(A,P,slots,s)
    for a in range(j+1):
        for k in range(a+1):
            assert sum(b*s**k*value(P,s)**a for s,b in samples)==int(a==0)
    # Also check the direct, unreduced interpolation rule independently.
    points = list(range(1,j*data["curve_degree_bound"]+2))
    weights = read_power(P,points)
    for l in range(len(points)):
        assert sum(b*s**l for s,b in zip(points,weights))==remainder([0]*l+[1],P)[0]
    # Expand all ordered words on the distinct scalar coefficient functions.
    # Every slot is either constant or one of these functions.
    polys = set(tuple(F(*z) for z in v[3]) for v in data["replace_on_target"])
    polys.add((F(1),))
    values = {g:[value(g,s) for s,b in samples] for g in polys}
    words = 0
    for word in product(polys,repeat=j):
        total = F(0)
        for i,(s,b) in enumerate(samples):
            for g in word:
                b *= values[g][i]
            total += b
        expected = 1
        for g in word:
            expected *= remainder(g,P)[0]
        assert total==expected
        words += 1
    print(file,"samples",len(samples),"ordered coefficient words",words,"array terms",terms)
    return terms


def orbits(n,a,b,c,d):
    rem = set(range(n))
    answer = []
    while rem:
        block = [rem.pop()]
        for x in block:
            for y in ((a*x+b)%n,(c*x+d)%n):
                if y in rem:
                    rem.remove(y)
                    block.append(y)
        answer.append(len(block))
    return answer


def check_affine(n):
    units = [j for j in range(n) if gcd(j,n)==1 and (n%4 or j%4==1)]
    total = 0
    sizes = [t for t in range(1,n+1) if n%t==0]
    fixed = {(a,b):{t for t in sizes if b%gcd(a-1,t)==0}
             for a in units for b in range(n)}
    for a,b,c,d in product(units,range(n),units,range(n)):
        M = max(t for t in fixed[a,b]&fixed[c,d]
                if any(((a-1)*x+b)%t==((c-1)*x+d)%t==0 for x in range(t)))
        nums = orbits(n,a,b,c,d)
        assert min(nums)*M==n and all(z%min(nums)==0 for z in nums)
        total += 1
    return total


if __name__=="__main__":
    assert __debug__
    replay("root-3.json",3,2,3)
    replay("root-4.json",4,-4,4)
    replay("root-349.json",2**40,2,None)
    A = Pair(2**40)
    other = Pair(A.q,1)
    u = cube(A.law(False))["entries"]
    v = cube(other.law(False))["entries"]
    assert len(u)==len(v)
    diff = [(a,b) for a,b in zip(u,v) if a!=b]
    assert len(diff)==1 and diff[0][0][:3]==diff[0][1][:3]
    print("Side",A.N,"changed index",diff[0][0][:3],"slope from 1 to",A.q+1)
    count = size = 0
    for q in range(2,65):
        for r in range(2,q+1):
            if q%r==0:
                A = Pair(q,2**(q//r))
                P,slots = A.carry(r,2)
                size += verify_changes(A,P,slots,3)
                count += 1
    print("Carry cases",count,"array terms",size)
    print("Ordered generator pairs for affine actions through modulus 20:",
          sum(check_affine(n) for n in range(2,21)))
