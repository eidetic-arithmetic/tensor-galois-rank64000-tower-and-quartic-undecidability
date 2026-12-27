"""Independent polynomial and tangent-matrix checks for Tensor-Order."""
from collections import defaultdict
from functools import reduce
from math import gcd
from pathlib import Path
from random import Random
import json
from tensor_order import chain, curve, check_maps
from one_multiplication import linearized_dimension


def insert(v,basis,p):
    """Incremental column elimination."""
    v = {r:x%p for r,x in v.items() if x%p}
    while v:
        i = min(v)
        c = v[i]
        if i not in basis:
            scale = pow(c,-1,p)
            basis[i] = {r:x*scale%p for r,x in v.items()}
            return True
        for r,x in basis[i].items():
            a = (v.get(r,0)-c*x)%p
            if a:
                v[r] = a
            else:
                v.pop(r,None)
    return False


def differential(n,entries):
    m = n*n
    cols = [defaultdict(int) for _ in range(3*m)]
    for i,j,k,c in entries:
        for a in range(n):
            cols[i*n+a][(a,j,k)] -= c
            cols[m+j*n+a][(i,a,k)] -= c
            cols[2*m+a*n+k][(i,j,a)] += c
    return cols


def nullspace(cols,p):
    rows = defaultdict(dict)
    for j,v in enumerate(cols):
        for i,x in v.items():
            rows[i][j] = x
    pivots = {}
    for v in rows.values():
        insert(v,pivots,p)
    vectors = []
    for i in range(len(cols)):
        if i not in pivots:
            z = {i:1}
            for j,row in sorted(pivots.items(),reverse=True):
                c = -sum(x*z.get(k,0) for k,x in row.items())%p
                if c:
                    z[j] = c
            vectors.append(z)
    return vectors


def apply(cols,z,p):
    result = defaultdict(int)
    for j,a in z.items():
        for i,b in cols[j].items():
            result[i] += a*b
    return {i:x%p for i,x in result.items() if x%p}


def contact(data,p):
    """Compute the first nonzero minor term without the characters.

    The first two error powers are d and d+1<2d. Below 2d the Schur
    complement uses just the action of the perturbation on kernel to
    cokernel. Test that action on the full tensor at the closed point.
    """
    n = data["side"]
    base = differential(n,data["target"]["entries"])
    ker = nullspace(base,p)
    assert len(ker)==3 and not any(apply(base,z,p) for z in ker)
    image = {}
    for c in base:
        insert(c,image,p)
    assert len(image)==len(base)-3
    layers = check_maps(data)
    assert max(layers) < 2*min(layers)
    for d in sorted(layers):
        perturbation = differential(n,layers[d])
        for z in ker:
            if insert(apply(perturbation,z,p),image,p):
                return d
    raise AssertionError("no minor detected below twice the first error power")


def counts():
    rng = Random(270012)
    size = 0
    for n in range(3,103):
        for cusp in [False,True]:
            data = chain(n,cusp)
            extra = check_maps(data)
            assert data["order"]==3*2**(n-1)
            assert data["side"]==4*n+9 and len(extra)==1+int(cusp)
            assert data["gcd"]==(1 if cusp else 2**n-1)
            if cusp and n in (3,40):
                assert data==json.loads(Path(f"order-{data['side']}.json").read_text())
            size += len(data["source"]["entries"])
    print("200 squaring chains through side 417, nonzero entries tested:",size)
    for n in (3,8,20,40,100):
        D = 2**n-1
        N = 4*n+9
        bound = (D-2)//(3*N*N-2)+1
        print("n",n,"side",N,"minimum leading order",3*2**(n-1),
              "error lower bound",bound,"diagonal error",D)
    sizes = []
    for _ in range(600):
        exps = [rng.randint(1,500)*rng.randint(1,8) for j in range(rng.randint(1,7))]
        data = curve(exps)
        assert sorted(check_maps(data))==sorted(set(exps))
        assert data["gcd"]==reduce(gcd,exps)
        sizes.append(data["side"])
    print("600 prescribed monomial curves, largest side",max(sizes))


def main():
    counts()
    for n in range(3,8):
        data = chain(n)
        D = 2**n-1
        single = chain(n,False)
        orders = []
        for p in (2,3,5,7,11,13):
            assert linearized_dimension(data["source"],p)==2
            assert linearized_dimension(single["source"],p)==2+(D%p==0)
            e = contact(data,p)
            assert e==min(i for i in (D-1,D) if i%p)
            orders.append(e)
        print("side",data["side"],"first maximal-minor orders for p = 2,3,5,7,11,13:",orders)


if __name__=="__main__":
    main()
