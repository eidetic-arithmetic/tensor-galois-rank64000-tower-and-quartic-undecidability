"""Rational tables, branch curves and power interpolation in Tensor-Branches.

Run 'python3 -B root_branches.py 3 --power 3 --write root-3.json'.
Use 'python3 -B root_branches.py 4 --quadratic --power 4 --write root-4.json'
for the quadratic factor of x^4+4. Printing weights allocates the full list. The default family uses c=2.
Indices start at zero. Coefficients of polynomials start at exponent zero.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from exact_stabilizer import cube, table


def chain(q):
    if not isinstance(q,int) or q<2:
        raise ValueError("q must be at least two")
    n = 1
    out = []
    for bit in bin(q)[3:]:
        out.append((n,n))
        n *= 2
        if bit=="1":
            out.append((n,1))
            n += 1
    assert n==q
    return out


def polynomial_product(*lists):
    f = [1]
    for g in lists:
        h = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                h[i+j] += a*b
        f = h
    return f


def value(f,x):
    v = 0
    for c in reversed(f):
        v = v*x+c
    return v


def remainder(f,P):
    """P monic."""
    a = list(f)
    assert P[-1]==1
    while len(a)>=len(P):
        c = a[-1]
        for i,b in enumerate(P):
            a[len(a)-len(P)+i] -= c*b
        a.pop()
    return a+[0]*(len(P)-1-len(a))


def read_power(P,points):
    """Constant term mod P of all Lagrange basis polynomials."""
    if len(set(points)) != len(points):
        raise ValueError("distinct points required")
    Q = polynomial_product(*[[-s,1] for s in points])
    out = []
    for t in points:
        H = Q[1:]
        for i in reversed(range(1,len(H))):
            H[i-1] += t*H[i]
        out.append(F(remainder(H,P)[0],value(H,t)))
    return out


def plane_weights(P,points,j):
    """Restrict to functions of total degree j in P and sP by exact elimination."""
    r = len(P)-1
    # The last row block includes all exponents. For earlier powers, reduce
    # s^r=P(s)−(lower powers of s). Leading degrees are distinct.
    tests = [(a,k) for a in range(j+1) for k in range(1+(a if a==j else min(r-1,a)))]
    b = [F(a==0) for a,k in tests]
    basis = {}
    for i,s in enumerate(points):
        v = [F(value(P,s)**a*s**k) for a,k in tests]
        w = [F(l==i) for l in range(len(points))]
        for h,(u,z) in basis.items():
            if v[h]:
                w = [a-v[h]*c for a,c in zip(w,z)]
                v = [a-v[h]*c for a,c in zip(v,u)]
        if any(v):
            h = next(k for k,c in enumerate(v) if c)
            basis[h] = ([a/v[h] for a in v],[a/v[h] for a in w])
        if len(basis)==len(tests):
            break
    result = [F(0)]*len(points)
    for h,(u,z) in basis.items():
        result = [a+b[h]*v for a,v in zip(result,z)]
        b = [a-b[h]*c for a,c in zip(b,u)]
    assert not any(b)
    return result


def ratio(c):
    c = F(c)
    return [c.numerator,c.denominator]


class Pair:
    def __init__(self,q,c=2):
        if type(c)!=int or not c:
            raise ValueError("this generator uses a nonzero integer c")
        self.q,self.c = q,c
        self.add = chain(q)
        self.n = [1]+[i+j for i,j in self.add]
        self.m = 4+2*len(self.n)
        self.N = 4*self.m+5
        self.v = {i:4+j for j,i in enumerate(self.n)}
        self.u = {i:4+len(self.n)+j for j,i in enumerate(self.n)}

    def law(self,source):
        names = ["h","a","b","z"]+[f"{x}{i}" for x in "vu" for i in self.n]
        t = [(0,0,0,1),(1,1,1,1),(2,2,2,1)]
        t.extend((0,i,i,i+1) for i in range(1,self.m))
        for block in (self.v,self.u):
            if source:
                t.append((1,block[1],1,1))
            for i,j in self.add:
                t.append((block[i],block[j],block[i+j],1))
        t.extend([(2,self.v[self.q],3,1 if source else self.c),(2,self.u[self.q],3,1)])
        return table(names,t)

    def carry(self,r,gamma):
        if r<2 or self.q%r or gamma**(self.q//r)!=self.c:
            raise ValueError("need r|q, r>1 and gamma^(q/r)=c")
        P = [-gamma]+[0]*(r-1)+[1]
        ones = [1]
        carry = [0]*r+[F(1,gamma)]
        return P, {i+j:(ones if i%r+j%r < r else carry,ones) for i,j in self.add}

    def quadratic(self):
        if (self.q,self.c)!=(4,-4):
            raise ValueError("this option uses x^4+4")
        P = [2,-2,1]
        L = {i: remainder([0]*i+[1],P) for i in self.n}
        # s^4=-4 modulo P, so s^(-n) = -s^(4-n)/4.
        slots = {}
        for i,j in self.add:
            n = i+j
            h = remainder([0]*(4-n)+[F(-1,4)],P)
            slots[n] = (polynomial_product(L[i],L[j],h),polynomial_product(L[n],h))
        return P,slots

    def positions(self,P,slots):
        """Nonconstant or replaced entries in the encoded orbit curve."""
        def entry(i,j,k):
            return (1+i,1+j,3*self.m+3+k)
        edits = {entry(1,self.v[1],1):[0]+P,entry(1,self.u[1],1):P}
        for i,j in self.add:
            for block,g in zip((self.v,self.u),slots[i+j]):
                edits[entry(block[i],block[j],block[i+j])] = g
        return edits

    def certificate(self,power=None,quadratic=False):
        source = cube(self.law(True))
        target = cube(self.law(False))
        obj = dict(q=self.q,c=self.c,side=self.N,chain=self.add,basis=source["basis"],
                   source=source["entries"],target=target["entries"])
        if power is None:
            return obj
        if power<1:
            raise ValueError("power must be positive")
        P,slots = self.quadratic() if quadratic else self.carry(self.q,self.c)
        edits = self.positions(P,slots)
        d = max(len(g)-1 for g in edits.values())
        points = []
        s = 1
        while len(points)<power*d+1:
            if all(value(g,s) for g in edits.values()):
                points.append(s)
            s += 1
        w = plane_weights(P,points,power)
        obj.update(power=power, root_polynomial=P, curve_degree_bound=d,
                   replace_on_target=[[*i,list(map(ratio,g))] for i,g in sorted(edits.items())],
                   samples=[[s,ratio(c)] for s,c in zip(points,w) if c])
        return obj


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("q",type=int)
    cli.add_argument("--power",type=int)
    cli.add_argument("--quadratic",action="store_true")
    cli.add_argument("--write",type=Path)
    opt = cli.parse_args()
    if opt.quadratic and opt.q != 4:
        cli.error("--quadratic uses q=4")
    A = Pair(opt.q,-4 if opt.quadratic else 2)
    r = 2 if opt.quadratic else A.q
    data = A.certificate(opt.power,opt.quadratic)
    print("side",A.N,"rational slope",r+1,"slope over root field",1,
          "source nnz",len(data["source"]))
    if opt.power:
        print("power",opt.power,"sample points",len(data["samples"]))
    if opt.write:
        opt.write.write_text(json.dumps(data,separators=(",",":"))+"\n")
