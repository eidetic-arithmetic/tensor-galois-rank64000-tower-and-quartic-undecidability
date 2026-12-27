"""Eight marker identities, entropy and two constructive auxiliary rank tests."""
from fractions import Fraction as Q
from itertools import product
from math import comb, log2, prod

from check_subset_cubes import weak_compositions
from check_w_orbits import W, var
from subset_cubes import interpolate
from tensor_recovery import (monomial_arc, radical_arc, sampled_vectors, tight_factor)
from w_orbits import covariants, image


def r(t,s):
    a = t[0]
    i,p = covariants(t)[3:5]
    j = covariants(tuple(t[u^s] for u in range(8)))[3]*(-1)**s.bit_count()
    twice = a*j+t[s]*i
    assert all(v%2==0 for v in twice.values())
    return i,p,t[s],type(twice)((k,x//2) for k,x in twice.items())


def markers():
    g = [tuple(var(4*i+l) for l in range(4)) for i in range(3)]
    det = prod(a*d-b*c for a,b,c,d in g)
    source = image(g)
    coeff = 0
    for s in range(8):
        # Verify divisibility in the output polynomial ring, before pullback.
        r(tuple(var(i) for i in range(8)),s)
        i,p,x,y = r(source,s)
        for h in range(1,7):
            def term(k):
                b = [s>>i&1 for i in (2,1,0)]
                return prod(a[k]**(h-1)*a[k+2*l] for a,l in zip(g,b))
            rhs = det**(h-1)*(term(0)+(-1)**(h-1)*term(1))
            assert x==rhs
            x,y = y,i*y+p*x
            coeff += len(rhs)
    print("signed third markers",48,"identities",coeff,"coefficients")


def quotients():
    sets = [list(product(range(2),repeat=3)),
            [(x,y) for x in range(4) for y in range(4-x)],
            [(0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,0,1),(1,0,1)]]
    for basis in sets:
        d = len(basis)
        bound = 2*max(map(sum,basis))
        coeff = list(interpolate(bound))
        output = {}
        for t,w in coeff:
            terms = monomial_arc(basis,t)
            for i,j,k in product(range(d),repeat=3):
                value = sum(x[i]*y[j]*z[k] for x,y,z in terms)
                output[i,j,k] = output.get((i,j,k),0)+w[0]*value
        assert all(y==int(tuple(x+z for x,z in zip(basis[i],basis[j]))==basis[k])
                   for (i,j,k),y in output.items())
        print("quotient of dimension",d,"product coefficients",len(output),"degree",bound)


def sample_test():
    # d=3 is the first nontrivial square-zero ideal with no perfect pairing.
    d,j,m = 3,8,16
    q = (j+m)//3
    base,moment = sampled_vectors(lambda u:radical_arc(d,u),j,m)
    moments = {(p,i):moment(p,i) for p in range(j+1) for i in (None,0,1,2)}
    goal = {(0,0,0):1,(1,0,1):1,(0,1,1):1,(2,0,2):1,(0,2,2):1}
    assert moments[0,None]==goal
    # D=3 in the manuscript suffices for the Laurent exponents.
    for (p,i),val in moments.items():
        if (i is None and 0<p<m-3) or (i is not None and p<q-3):
            assert not val
    count = errors = 0
    for a,b,c,t in weak_compositions(j,4):
        p = [a,b,c]
        for idx in product(range(d),repeat=3):
            u = sum(w*prod(v[i][p[i]+t][idx[i]] for i in range(3)) for w,v in base)
            v = moments[t,None].get(idx,0)
            v += sum(moments[p[i],i].get(idx,0) for i in range(3))
            assert v==u
            errors += int(u!=(goal.get(idx,0) if t==0 else 0))
            count += 1
    print("Laurent reading",len(base),"terms per main mask",count,"checks",
          errors,"entries need correction")


def arithmetic():
    p = [0.67,0.28,0.05]
    assert -sum(x*log2(x) for x in p)>1.1
    for n in (1,8,64,512,4096,None):
        x,v = tight_factor(n)
        print("n",n,"exponent",format(x,".10f"),"normalized",format(v,".10f"))
    dim = 256**2 + 131072
    assert dim==768*16**2
    rate = 4**9+131072
    assert 768*2**9==rate
    print("different split products, dimension",dim,"rate",rate)


if __name__=="__main__":
    markers()
    quotients()
    sample_test()
    arithmetic()
