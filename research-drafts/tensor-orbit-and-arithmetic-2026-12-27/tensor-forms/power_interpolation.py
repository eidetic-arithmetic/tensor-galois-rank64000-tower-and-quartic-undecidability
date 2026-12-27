"""Exact interpolation on monomial paths, with polynomial certificates.

Input exponents include zero. The theorem is over an algebraically closed
field. A separable sample polynomial encodes its roots and the Lagrange
weights without approximating any root numerically.
"""
from argparse import ArgumentParser
from heapq import heappop,heappush
from math import gcd
from pathlib import Path
import json


def normalize(A):
    if not A or min(A) != 0 or max(A) <= 0:
        raise ValueError("exponents must be nonnegative, with zero and some positive exponent")
    g = gcd(*A)
    return sorted(set(t//g for t in A))


def endpoint(A):
    D = max(A)
    if len(A)==2:
        assert D==1
        return 0,0
    if len(A)==3:
        return (A[1]-1)*(D-1),D-1
    dist = [None]*D
    dist[0] = (0,0)
    queue = [(0,0)]
    while queue:
        t,l = heappop(queue)
        if dist[t%D] != (t,l):
            continue
        for a in A[1:-1]:
            cost = t+a,l+1
            pos = cost[0]%D
            if dist[pos] is None or dist[pos]>cost:
                dist[pos] = cost
                heappush(queue,cost)
    return max(v for v,l in dist)-D+1,max(l for v,l in dist)


def formula(A,j=None):
    A = normalize(A)
    D = A[-1]
    cm,lm = endpoint(A)
    cp,lp = endpoint(sorted(D-a for a in A))
    threshold = max(2*lm,2*lp,(3*(cm+cp)+8+D-1)//D)
    j = threshold if j is None else j
    if j < 1:
        raise ValueError("power must be positive")
    return {"exponents":A,"left":cm,"right":cp,"threshold":threshold,
            "power":j,"applicable":j>=threshold,
            "eventual_value":D*j-cp-max(1,cm)+2}


def support(A,j):
    """Exact j-fold sumset encoded in bits."""
    mask = 1
    for _ in range(j):
        new = 0
        for a in A:
            new |= mask<<a
        if new==mask:
            break
        mask = new
    return mask


def certify(A,j=None,prime=None):
    """Construct sample polynomial over Q or F_p, and verify via remainders."""
    from sympy import Poly, Symbol, isprime
    f = formula(A,j)
    if not f["applicable"]:
        raise ValueError("power is below the theorem's sufficient threshold")
    if prime is not None and not isprime(prime):
        raise ValueError("field characteristic must be prime or omitted")
    ell = max(1,f["left"])
    A,j = f["exponents"],f["power"]
    m,N = f["eventual_value"],A[-1]*j
    s = N-m
    # In positive characteristic the proof may use an extension field.
    # Look for a separable choice in the prime field first.
    t = Symbol("t")
    if m==N+1:
        Q = {0:1,m:1}
        if prime and m%prime==0:
            Q[1]=1
    else:
        Q = {0:1,m:1}
        if ell>1:
            Q[ell-1]=1
    def separable(poly):
        q = Poly.from_dict({(i,):c for i,c in poly.items()},t,modulus=prime)
        return q.gcd(q.diff()).degree()==0
    if prime is None and N>100000:
        weights = {0:1}
        if ell>1:
            weights[ell-1]=-1
        data = dict(f,field=0,polynomial=sorted(Q.items()),
                    remainder_functional=sorted(weights.items()))
        symbolic_check(data)
        return data
    if not separable(Q):
        found = False
        for k in range(max(ell-1,s)+1,m-s):
            if prime and k%prime==0:
                continue
            for a in range(1,(prime if prime else m+2)):
                candidate = {**Q,k:a}
                if separable(candidate):
                    Q,found = candidate,True
                    break
            if found:
                break
        if not found:
            raise ValueError("this coefficient search needs a larger base field")
    assert Q[0] and Q[m]==1 and separable(Q)
    # The functional on remainders is [1] minus [t^(ell-1)] if ell>1.
    weights = {0:1}
    if ell>1:
        weights[ell-1]=-1
    data = dict(f,field=prime or 0,polynomial=sorted(Q.items()),
                remainder_functional=sorted(weights.items()))
    verify(data)
    return data


def symbolic_check(data):
    """Large characteristic-zero shortcut using the two proven endpoint gaps."""
    f = formula(data["exponents"],data["power"])
    assert all(f[k]==data[k] for k in f) and f["applicable"] and data["field"]==0
    m,ell = f["eventual_value"],max(f["left"],1)
    n = f["power"]*f["exponents"][-1]
    Q = {0:1,m:1}
    w = {0:1}
    if ell>1:
        Q[ell-1]=1
        w[ell-1]=-1
    assert dict(data["polynomial"])==Q
    assert dict(data["remainder_functional"])==w
    # In characteristic zero both a binomial and the trinomial 1+t^r+t^m
    # have simple roots for 0 < r < m. The proof gives the moment identities.
    assert max(ell-1,n-m)<m and n-f["right"]+1==m+ell-1
    assert max(0,n-m)+ell-1<m


def verify(data):
    """Independent division check on every possible monomial of the tensor power."""
    from sympy import Poly, Symbol
    Q = dict(data["polynomial"])
    p = data["field"] or None
    w = dict(data["remainder_functional"])
    A,j = data["exponents"],data["power"]
    m = max(Q)
    assert Q[m]==1 and Q[0] and m==data["eventual_value"] and max(w)<m
    q = Poly.from_dict({(i,):c for i,c in Q.items()},Symbol("t"),modulus=p)
    assert q.gcd(q.diff()).degree()==0
    mask = support(A,j)
    ell = max(1,data["left"])
    assert (mask>>ell)&((1<<(m-1))-1) == (1<<(m-1))-1
    # Recurrence for the functional on t^d reduced modulo Q.
    L = [w.get(i,0) for i in range(m)]
    for i in range(m,mask.bit_length()):
        t = -sum(a*L[i-m+k] for k,a in Q.items() if k<m)
        L.append(t%p if p else t)
    assert L[0]==1
    assert all(L[i]==0 for i in range(1,mask.bit_length()) if (mask>>i)&1)
    return mask.bit_count()


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("exponents",type=int,nargs="+")
    p.add_argument("--power",type=int)
    p.add_argument("--prime",type=int)
    p.add_argument("--save",type=Path)
    a = p.parse_args()
    data = formula(a.exponents,a.power)
    if a.save:
        data = certify(a.exponents,a.power,a.prime)
        a.save.write_text(json.dumps(data,indent=2)+"\n")
    print(data)
