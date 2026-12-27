"""Finite lower bounds for ordered binary-block algorithms and a formal inverse.

The variable Y has eight coordinates in lexical order 000 through 111.
An integer encodes a monomial by assigning 8 bits per exponent. All precision
bounds in this module are less than 128.  Polynomials are sparse dictionaries.
"""
from fractions import Fraction as Q
from math import comb


def terms(j,h,field=0):
    """Number of ordered orbits forced for a matching unequal block pair.

    field is the size of a finite field, 0 for infinite characteristic !=2,
    -2 for infinite characteristic 2. Uses the best averaging window.
    """
    if not (0<h<=j and j%2==h%2 and 3*h<=j+2):
        raise ValueError("Inadmissible imbalance")
    n = (j-3*h+2)//2
    tau = 2 if field==-2 or (field>0 and field%2==0) else 1
    v = tau*(n+1)
    if field in (0,-2):
        return v
    if field<2:
        raise ValueError("Need a finite field cardinality")
    # For a nonzero vector with last nonzero coordinate s there
    # are (q-1)q^s choices. Divide the total demand by (q-1)q^(d-1).
    # Every orbit is nonzero at most that many times.
    acc = Q(0)
    for s in range(n+1):
        acc = acc/field + tau*(n+1-s)
        if s and acc<=v:
            break
        v = acc
    return (v.numerator+v.denominator-1)//v.denominator if isinstance(v,Q) else v


def cost(j,field=0):
    return sum(comb(j,(j-h)//2)*terms(j,h,field)
               for h in range(2-j%2,(j+2)//3+1,2))


def order(mon):
    r = 0
    while mon:
        r += mon&255
        mon >>= 8
    return r


def add(x,y,weight=1):
    a = x.copy()
    for k,v in y.items():
        z = a.get(k,0)+v*weight
        if z:
            a[k] = z
        else:
            a.pop(k,None)
    return a


def multiply(x,y,precision):
    z = {}
    for i,a in x.items():
        for j,b in y.items():
            if order(i+j)<=precision:
                z[i+j] = z.get(i+j,0)+a*b
    return {k:v for k,v in z.items() if v}


def entry(h,abc,d):
    word = [(abc>>i)&1 for i in (2,1,0)]
    result = {}
    for c in range(2):
        x = {0:1}
        for mat,row in zip(h,word):
            x = multiply(x,mat[row*2+c],d)
        result = add(result,x)
    return result


def coordinate(i):
    return {1<<(8*i):1,**({0:1} if i in (0,7) else {})}


def inverse(precision):
    if not 0<=precision<128:
        raise ValueError("Use precision from 0 to 127")
    h = [[{0:1},{},{},{0:1}] for _ in range(3)]
    for deg in range(1,precision+1):
        diff = [add(coordinate(i),entry(h,i,deg),-1) for i in range(8)]
        for i in range(8):
            word = [(i>>s)&1 for s in (2,1,0)]
            col = int(sum(word)>1)
            site = next((l for l,b in enumerate(word) if b!=col),0)
            j = 2*word[site]+col
            assert all(order(k)==deg for k in diff[i])
            h[site][j] = add(h[site][j],diff[i])
    return h


if __name__=="__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("power",type=int)
    p.add_argument("--field",type=int,default=0)
    a = p.parse_args()
    t = cost(a.power,a.field)
    print("ordered binary-block lower bound",t,"ratio to j 2^j",t/(a.power<<a.power))
