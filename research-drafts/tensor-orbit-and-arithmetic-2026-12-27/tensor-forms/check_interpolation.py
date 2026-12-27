"""Check the interpolation formulas, low-degree ranks and formal curve step."""
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
from collections import Counter
import json
from power_interpolation import formula,certify,support,normalize,verify,symbolic_check
from recover_limits import Matrices,transpose,eye


def path_checks():
    A = json.loads(Path("cusp-samples.json").read_text())
    big = json.loads(Path("cusp-large-samples.json").read_text())
    symbolic_check(big)
    symbolic_check(A)
    print("Cusp at side 21, power",A["power"],"support",verify(A),
          "minimum samples on the path",A["eventual_value"])
    print("Side 169 symbolic threshold",big["threshold"],"samples",big["eventual_value"])
    stats = Counter()
    total = 0
    for mask in range(1,1<<8):
        A = [0]+[1+i for i in range(8) if mask>>i&1]
        data = formula(A)
        j = data["threshold"]
        # Independent explicit sumsets and missing exponents, including scaled lists.
        B = normalize(A)
        for r in (j,j+1,j+5):
            bits = support(B,r)
            n = B[-1]*r
            left = max([a+1 for a in range(n//2+1) if not (bits>>a)&1]+[0])
            right = max([a+1 for a in range(n//2+1) if not (bits>>(n-a))&1]+[0])
            assert left==data["left"] and right==data["right"]
            assert formula(A,r)["eventual_value"]==n-right-max(1,left)+2
        for p in (None,2,3,5):
            obj = certify(A,j,p)
            total += verify(obj)
            stats[p or 0]+=1
    print("Separability and interpolation certificates by characteristic:",dict(stats))
    print("Verified monomial coefficients:",total)


def circuit(points,j,p):
    # Construct the degree filtration and a compatible basis by evaluation.
    F = Matrices(p)
    one = [1]*len(points)
    coords = transpose(points)
    mul = lambda a,b:[x*y%p for x,y in zip(a,b)]
    layers = [[one]]
    allrows = [one]
    for t in range(1,j+2):
        extra = []
        old = len(allrows)
        for row in layers[-1]:
            for x in coords:
                v = mul(x,row)
                if len(F.independent(allrows+[v]))>len(allrows):
                    allrows.append(v)
                    extra.append(v)
        assert len(allrows)==old+len(extra)
        layers.append(extra)
    h = list(map(len,layers))
    assert len(allrows)==len(points) and h[-1]==1
    relation, = F.kernel(allrows[:-1])
    assert all(relation)
    # Test the proof's formal extension for every positive admissible pair.
    count = 0
    for t in range(1,j+1):
        a = h[t]
        if not 0<a==h[t+1]<=t:
            continue
        V = [u for L in layers[:t] for u in L]
        W = layers[t]
        r = len(V)
        for x in coords+[F.add(coords[0],coords[1],i) for i in range(1,p)]:
            if len(F.independent(V+[mul(x,u) for u in V]))==r+a:
                break
        else:
            raise AssertionError("no linear projection found")
        rows = V+W+[mul(x,u) for u in W]
        assert len(F.independent(rows))==len(rows)
        projections = {tuple(y):[F.solve(transpose(rows),mul(y,u)) for u in V+W]
                       for y in [x]+coords}

        def shift(v):
            front = F.act(transpose(projections[tuple(x)][:r]),v[:r])
            assert not any(front[r+a:])
            return front[:r+a]+v[r:]

        def apply(y,v):
            head = projections[tuple(y)]
            z = F.act(transpose(head),v[:r+a])
            for d in range(1,(len(v)-r)//a):
                u = F.act(transpose(head[r:]),v[r+d*a:r+(d+1)*a])
                for _ in range(d):
                    u = shift(u)
                z = F.add(z+[0]*a,u)
            return z
        for v in eye(r+3*a):
            for y,z in zip(coords,coords[1:]):
                assert apply(y,apply(z,v))==apply(z,apply(y,v))
        count += 1
    return h,count


def grids():
    # A complete intersection of two split polynomials in the affine plane.
    # The top dependence is the product of the two univariate relations.
    total = 0
    for d in (1,2,3,4):
        for e in range(max(d+1,3),d+5):
            pts = list(product(range(e),range(d)))
            # y takes d values. x has e values and gives a finite projection.
            j = d+e-3
            h,c = circuit(pts,j,101)
            assert h==[min(t+1,d,j+2-t) for t in range(j+2)]
            assert len(pts)-1==d*(j-d+3)-1
            total += c
    print("Complete-intersection circuits: 15, tested constant pairs:",total)


if __name__=="__main__":
    path_checks()
    grids()
